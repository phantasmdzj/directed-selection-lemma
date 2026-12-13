import MultiScale

/- Prefix columns. Slots use one-based heights. The selection function is the
   same for both rows and is fixed before either of the rows is supplied. -/
namespace PrefixGap
open Finset ShortLists
set_option maxHeartbeats 1000000

abbrev Row (m : ℕ) := Fin m → ℕ
abbrev Slot (m : ℕ) := Fin m × ℕ
def Fits {m : ℕ} (J : ℕ) (a : Row m) := ∀ i, a i ≤ J
def Gain {m : ℕ} (a b : Row m) (x : Slot m) := a x.1 < x.2 ∧ x.2 ≤ b x.1

def firstEmpty {m : ℕ} (J : ℕ) (a : Row m) : Finset (Slot m) :=
  (univ.filter (fun i => a i < J)).image (fun i => (i, a i+1))

theorem firstEmpty_card {m J : ℕ} (a : Row m) : #(firstEmpty J a) ≤ m := by
  refine card_image_le.trans ?_
  simpa using (card_le_univ (univ.filter (fun i => a i < J)))

theorem firstEmpty_hit {m J : ℕ} (a b : Row m) (hb : Fits J b)
    (hg : (∑ i, a i) < ∑ i, b i) :
    ∃ x ∈ firstEmpty J a, Gain a b x := by
  have hx : ∃ i, a i < b i := by
    by_contra! h
    exact (not_lt.mpr (sum_le_sum (fun i _ => h i))) hg
  obtain ⟨i,hi⟩ := hx
  exact ⟨(i,a i+1),mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.trans_le (hb i)⟩,rfl⟩,
    Nat.lt_succ_self _,hi⟩

def layer {m : ℕ} (J r : ℕ) (a : Row m) (j : ℕ) : Mask m :=
  univ.filter (fun i => j < r * a i / J)

theorem layer_sum {m J r : ℕ} (_hj : 0 < J) (a : Row m) (ha : Fits J a) :
    (∑ j ∈ range r, #(layer J r a j)) = ∑ i, r * a i / J := by
  simp only [layer, card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← card_filter]
  have hr : r*a i/J ≤ r := Nat.div_le_of_le_mul (by
    simpa [mul_comm] using (Nat.mul_le_mul_left r (ha i)))
  have eq : (range r).filter (fun j => j < r*a i/J) = range (r*a i/J) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [eq,card_range]

theorem some_layer {m J r : ℕ} (hj : 0 < J) (hr : 0 < r)
    (a b : Row m) (ha : Fits J a) (hb : Fits J b)
    (hg : r*(∑ i, a i) + 2*m*J ≤ r*(∑ i, b i)) :
    ∃ j ∈ range r, #(layer J r a j) + (m+r-1)/r ≤ #(layer J r b j) := by
  have hA : (∑ i, r*a i/J)*J ≤ r*(∑ i, a i) := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)
  have hB : r*(∑ i, b i) ≤ (∑ i, r*b i/J)*J + m*J := by
    have hh := sum_le_sum (s:=univ) (fun i _ => show r*b i ≤ r*b i/J*J+J by
      have eq := Nat.div_add_mod (r*b i) J
      have := Nat.mod_lt (r*b i) hj
      rw [Nat.mul_comm J] at eq
      omega)
    simpa [sum_add_distrib, ← sum_mul, ← mul_sum] using hh
  have hsum : (∑ j ∈ range r, #(layer J r a j)) + m ≤ ∑ j ∈ range r, #(layer J r b j) := by
    rw [layer_sum hj a ha,layer_sum hj b hb]
    apply Nat.le_of_mul_le_mul_right _ hj
    rw [Nat.add_mul]
    rw [mul_assoc] at hg
    omega
  by_contra! no
  have hlt : ∀ j ∈ range r,
      #(layer J r b j)*r < #(layer J r a j)*r + m := by
    intro j hj'
    have hle : #(layer J r b j)*r + r ≤
        (#(layer J r a j)+(m+r-1)/r)*r := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right r (no j hj')
    rw [Nat.add_mul] at hle
    have := Nat.div_mul_le_self (m+r-1) r
    omega
  have h := sum_lt_sum_of_nonempty (s:=range r) (nonempty_range_iff.mpr (by omega)) hlt
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_mul] at h
  rw [Nat.mul_comm r m, ← Nat.add_mul] at h
  exact (not_lt.mpr (Nat.mul_le_mul_right r hsum)) h
end PrefixGap

namespace PrefixGap
open Finset ShortLists
set_option maxHeartbeats 1000000

private theorem key {s r D : ℕ} (hs : 2 ≤ s) (hd : s^2 ≤ D*r) :
    ((2 : ℝ) ^ (s+1) * ((s^2 : ℕ) : ℝ) *
      Real.exp (-((D : ℝ) * ((5*r*s : ℕ) : ℝ) / ((s^2 : ℕ) : ℝ)))) ^ s ≤
      Real.exp (-(2 * ((s^2 : ℕ) : ℝ))) := by
  have hsr : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ (s+1) ≤ Real.exp (s+1) := by
    calc
      _ ≤ Real.exp 1 ^ (s+1) := pow_le_pow_left₀ (by norm_num) he _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3 : ((s^2 : ℕ) : ℝ) ≤ Real.exp (2*s-2) := by
    have h : (s : ℝ) ≤ Real.exp (s-1) := by linarith [Real.add_one_le_exp ((s:ℝ)-1)]
    calc
      _ = (s:ℝ)^2 := by push_cast; rfl
      _ ≤ Real.exp (s-1)^2 := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
  have hdl : 5*(s:ℝ) ≤ D * ((5*r*s : ℕ) : ℝ) / ((s^2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h : (s:ℝ)^2 ≤ D*(r:ℝ) := by exact_mod_cast hd
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (s:ℝ) by positivity)]
  have base : (2:ℝ)^(s+1)*((s^2 : ℕ) : ℝ)*Real.exp
      (-((D : ℝ) * ((5*r*s : ℕ) : ℝ) / ((s^2 : ℕ) : ℝ))) ≤ Real.exp (-(2*s)) := by
    calc
      _ ≤ Real.exp (s+1)*Real.exp (2*s-2)*Real.exp (-(5*(s:ℝ))) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  calc
    _ ≤ Real.exp (-(2*s:ℝ))^s := pow_le_pow_left₀ (by positivity) base _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem dense {s r : ℕ} (hs : 2 ≤ s) (hr : 0 < r) :
    ∃ T : Mask (s^2) → Mask (s^2), (∀ A, #(T A) ≤ (80*r+8)*s) ∧
       ∀ A B, #A + (s^2+r-1)/r ≤ #B → Hit T A B := by
  let D := (s^2+r-1)/r
  have hd : s^2 ≤ D*r := by
    have h := Nat.div_add_mod (s^2+r-1) r
    rw [Nat.mul_comm r] at h
    have := Nat.mod_lt (s^2+r-1) hr
    unfold D
    omega
  have aux (d : ℕ) (hd0 : s^2 ≤ d*r) : 1 ≤ d := by
    cases d with
    | zero => rw [zero_mul] at hd0; nlinarith
    | succ n => exact Nat.succ_pos _
  have hd' : 1 ≤ D := aux D hd
  have pow (i : ℕ) : i+1 ≤ 2^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ];omega
  have hn : s^2+2 ≤ 2^(2*s)*D := by
    calc
      _ ≤ (s+1)^2 := by nlinarith
      _ ≤ (2^s)^2 := Nat.pow_le_pow_left (pow s) 2
      _ = 2^(2*s) := by rw [← pow_mul, Nat.mul_comm s]
      _ ≤ _ := Nat.le_mul_of_pos_right _ hd'
  obtain ⟨T,hT,hU⟩ := gap_of_key (by nlinarith : 3 ≤ s^2)
    (by omega : 1 ≤ s) hd' hn (key hs hd)
  exact ⟨T,fun A => (hT A).trans (by nlinarith),hU⟩

def height (r J j : ℕ) : ℕ := ((j+1)*J-1)/r+1
theorem layer_iff {m J r : ℕ} (hj : 0 < J) (hr : 0 < r)
    (a : Row m) (i : Fin m) (j : ℕ) :
    i ∈ layer J r a j ↔ height r J j ≤ a i := by
  simp only [layer, mem_filter, mem_univ, true_and, height]
  rw [Nat.succ_le_iff.symm, Nat.le_div_iff_mul_le hj, Nat.succ_le_iff,
      Nat.div_lt_iff_lt_mul hr, Nat.mul_comm r (a i)]
  have hp : 0 < (j+1)*J := by positivity
  rw [Nat.succ_eq_add_one]
  omega

theorem prefix_lists {s r J : ℕ} (hs : 2 ≤ s) (hr : 0 < r) (hj : 0 < J) :
    ∃ T : Row (s^2) → Finset (Slot (s^2)),
     (∀ a, #(T a) ≤ r*(80*r+8)*s) ∧
     (∀ a, ∀ x ∈ T a, 1 ≤ x.2 ∧ x.2 ≤ J) ∧
     ∀ a b, Fits J a → Fits J b →
       r*(∑ i, a i) + 2*s^2*J ≤ r*(∑ i, b i) →
        ∃ x ∈ T a ∪ T b, Gain a b x := by
  obtain ⟨S,hS,uS⟩ := dense hs hr
  let f := fun (j : ℕ) (i : Fin (s^2)) => (i,height r J j)
  let T := fun (a : Row (s^2)) => (range r).biUnion fun j =>
    (S (layer J r a j)).image (f j)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro a
    calc
      _ ≤ ∑ j ∈ range r, #((S (layer J r a j)).image (f j)) := card_biUnion_le
      _ ≤ ∑ _j ∈ range r, (80*r+8)*s := sum_le_sum fun _ _ => card_image_le.trans (hS _)
      _ = _ := by rw [sum_const,card_range,smul_eq_mul,mul_assoc]
  · intro a x hx
    obtain ⟨j,hj',hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hle : j+1 ≤ r := mem_range.mp hj'
    have hx' : height r J j ≤ J := (layer_iff hj hr (fun _ : Fin (s^2) => J) i j).mp (by
      simp [layer, Nat.mul_div_cancel _ hj, show j < r from hle])
    exact ⟨Nat.succ_pos _,hx'⟩
  · intro a b ha hb hg
    obtain ⟨j,hj',gap⟩ := some_layer hj hr a b ha hb hg
    obtain ⟨i,hib,hia,hh⟩ := uS _ _ gap
    refine ⟨f j i,?_,not_le.mp (fun h => hia ((layer_iff hj hr a i j).mpr h)),
      (layer_iff hj hr b i j).mp hib⟩
    rcases hh with hi|hi
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨j,hj',mem_image_of_mem _ hi⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,hj',mem_image_of_mem _ hi⟩))

#print axioms firstEmpty_card
#print axioms firstEmpty_hit
#print axioms prefix_lists
end PrefixGap

namespace PrefixGap
open Finset
set_option maxHeartbeats 1000000

private theorem outside_sum {m : ℕ} (S : Finset (Fin m)) (J : ℕ) :
    (∑ i, if i ∈ S then 0 else J) = (m-#S)*J := by
  calc
    _ = ∑ i ∈ Sᶜ, J := by
      have h : Sᶜ = univ.filter (fun i => i ∉ S) := by ext; simp
      rw [h,sum_filter]
      simp
    _ = _ := by rw [sum_const, smul_eq_mul, card_compl, Fintype.card_fin]

/-- Exact worst-case length test for one side. The uncovered columns can all be full. -/
theorem one_side_iff {m J D t : ℕ} :
    (∃ T : Row m → Finset (Slot m), (∀ a, #(T a) ≤ t) ∧
      (∀ a, ∀ x ∈ T a, 1 ≤ x.2 ∧ x.2 ≤ J) ∧
      ∀ a b, Fits J a → Fits J b → (∑ i, a i)+D ≤ ∑ i, b i →
         ∃ x ∈ T a, Gain a b x)
      ↔ (m-t)*J < D := by
  constructor
  · rintro ⟨T,hT,_,hit⟩
    by_contra! he
    let a : Row m := fun _ => 0
    let U := (T a).image Prod.fst
    let b : Row m := fun i => if i ∈ U then 0 else J
    have hu : #U ≤ t := card_image_le.trans (hT a)
    have hb : Fits J b := by intro i; unfold b; split <;> omega
    have hh : (∑ i, a i)+D ≤ ∑ i, b i := by
      simp only [a,b,sum_const_zero,zero_add,outside_sum]
      exact he.trans (Nat.mul_le_mul_right J (Nat.sub_le_sub_left hu m))
    obtain ⟨x,hx,hg⟩ := hit a b (fun _ => Nat.zero_le _) hb hh
    have hm : x.1 ∈ U := mem_image_of_mem _ hx
    simp [Gain,a,b,hm] at hg
    omega
  · intro he
    obtain ⟨U,_,hU⟩ := exists_subset_card_eq
      (s:= (univ : Finset (Fin m))) (n:=min m t) (by simp)
    let T := fun a : Row m => (U.filter (fun i => a i < J)).image (fun i => (i,a i+1))
    refine ⟨T,fun a => card_image_le.trans ((card_filter_le _ _).trans
      (hU.le.trans (min_le_right _ _))),?_,?_⟩
    · intro a x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨Nat.succ_pos _,(mem_filter.mp hi).2⟩
    · intro a b _ hb gap
      by_contra! bad
      have h : ∀ i, b i ≤ a i + (if i ∈ U then 0 else J) := by
        intro i
        by_cases hi : i ∈ U
        · rw [ite_eq_left hi, add_zero]
          by_contra! hbi
          exact bad (i,a i+1) (mem_image.mpr ⟨i,mem_filter.mpr
            ⟨hi,hbi.trans_le (hb i)⟩,rfl⟩) ⟨Nat.lt_succ_self _,hbi⟩
        · rw [ite_eq_right hi]
          exact (hb i).trans (Nat.le_add_left _ _)
      have hle := sum_le_sum (s:=univ) (fun i _ => h i)
      rw [sum_add_distrib,outside_sum,hU,show m-min m t = m-t by omega] at hle
      omega

theorem columns_k {k r J : ℕ} (hk : 2 ≤ k) (hr : 0 < r) (hj : 0 < J) :
    ∃ T : Row (k^10) → Finset (Slot (k^10)),
     (∀ a, #(T a) ≤ r*(80*r+8)*k^5) ∧
     (∀ a, ∀ x ∈ T a, 1 ≤ x.2 ∧ x.2 ≤ J) ∧
     ∀ a b, Fits J a → Fits J b →
       r*(∑ i, a i) + 2*k^10*J ≤ r*(∑ i, b i) →
        ∃ x ∈ T a ∪ T b, Gain a b x := by
  have hs : 2 ≤ k^5 := (by decide : 2 ≤ 2^5).trans (Nat.pow_le_pow_left hk 5)
  have h := prefix_lists hs hr hj
  rw [← pow_mul] at h
  exact h

#print axioms one_side_iff
#print axioms columns_k
end PrefixGap
