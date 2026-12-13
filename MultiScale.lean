import Directed

/- A single map of size O(k^20) with directed gap k^25.
   Uses the two-list statement at one threshold, with a new choice of scales. -/
namespace ShortLists
open Finset PhaseSelection RuzsaUniform.Coloring
abbrev Mask (m : ℕ) := Finset (Fin m)
def Hit {m : ℕ} (T : Mask m → Mask m) (A B : Mask m) : Prop :=
  ∃ i, i ∈ B ∧ i ∉ A ∧ (i ∈ T A ∨ i ∈ T B)
def Cut (m s l : ℕ) : Prop :=
  ∀ a : ℕ, ∃ P Q : Mask m → Mask m,
    (∀ A, #(P A) ≤ l) ∧ (∀ B, #(Q B) ≤ l) ∧
    ∀ A B, #A ≤ a → a+s ≤ #B →
       ∃ i, i ∈ B ∧ i ∉ A ∧ (i ∈ P A ∨ i ∈ Q B)

theorem cut_of_key {m s l t : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (key : ((2 : ℝ) ^ (t + 1) * m * Real.exp (-((s : ℝ) * l / m))) ^ t ≤
     Real.exp (-(2 * m : ℝ))) : Cut m s l := by
  intro a
  by_cases h : a+s ≤ m
  · exact atCut hm ht hs h key
  · refine ⟨fun _ => ∅, fun _ => ∅, by simp, by simp, ?_⟩
    intro A B _ hb
    have : #B ≤ m := by simpa using card_le_univ B
    omega

private theorem rank_indices {a b s : ℕ} (hs : 1 ≤ s)
    (hlo : a+2*s ≤ b+1) (hhi : b+2 ≤ a+4*s) :
    let j := (a+s-1)/s
    let l := b/s
    a ≤ j*s ∧ j*s+s ≤ b ∧ (j=l-1 ∨ j=l-2 ∨ j=l-3) := by
  dsimp
  set j := (a+s-1)/s
  set l := b/s
  have di : j*s + (a+s-1)%s = a+s-1 := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  have edi : j*s + (a+s-1)%s + 1 = a+s := by
    rw [di, Nat.sub_add_cancel (by omega)]
  clear di
  have dj : l*s + b%s = b := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  have hi := Nat.mod_lt (a+s-1) hs
  have hj := Nat.mod_lt b hs
  have low : j+1 ≤ l := by
    by_contra! hl
    have le : l ≤ j := by omega
    have := Nat.mul_le_mul_right s le
    omega
  have high : l ≤ j+3 := by
    by_contra! hl
    have le : j+4 ≤ l := by omega
    have hh := Nat.mul_le_mul_right s le
    rw [Nat.add_mul] at hh
    omega
  refine ⟨by omega,by omega,?_⟩
  have eq : l = j+1 ∨ l = j+2 ∨ l = j+3 := by omega
  rcases eq with e|e|e
  · exact Or.inl (by rw [e,Nat.add_sub_cancel])
  · exact Or.inr (Or.inl (by rw [e,Nat.add_sub_cancel]))
  · exact Or.inr (Or.inr (by rw [e,Nat.add_sub_cancel]))

theorem oneScale {m s l : ℕ} (hs : 1 ≤ s) (rule : Cut m s l) :
    ∃ T : Mask m → Mask m, (∀ A, #(T A) ≤ 4*l) ∧
       ∀ A B, #A + 2*s ≤ #B + 1 → #B + 2 ≤ #A + 4*s → Hit T A B := by
  classical
  unfold Cut at rule
  choose P Q hP hQ useCut using rule
  let T := fun A : Mask m =>
    P (((#A+s-1)/s)*s) A ∪ (Q ((#A/s-1)*s) A ∪
       (Q ((#A/s-2)*s) A ∪ Q ((#A/s-3)*s) A))
  refine ⟨T, ?_, ?_⟩
  · intro A
    dsimp [T]
    refine (card_union_le _ _).trans ?_
    have aux (x y z : ℕ) :
        #(Q x A ∪ (Q y A ∪ Q z A)) ≤ 3*l := by
      have h := (card_union_le (Q y A) (Q z A)).trans
        (Nat.add_le_add (hQ y A) (hQ z A))
      have h' := (card_union_le (Q x A) _).trans (Nat.add_le_add (hQ x A) h)
      omega
    exact (Nat.add_le_add (hP _ _) (aux _ _ _)).trans (by omega)
  · intro A B low high
    obtain ⟨ha,hb,hidx⟩ := rank_indices hs low high
    obtain ⟨i,hib,hia,hit⟩ := useCut _ A B ha hb
    refine ⟨i,hib,hia,?_⟩
    rcases hit with hi|hi
    · exact Or.inl (mem_union.mpr (Or.inl hi))
    · right
      dsimp [T]
      simp only [mem_union]
      rcases hidx with h|h|h <;> rw [h] at hi <;> tauto

theorem ladder {m s l : ℕ} (hs : 1 ≤ s)
    (rules : ∀ u v : ℕ, 1 ≤ u → s*l ≤ u*v → Cut m u v) (n : ℕ) :
    ∃ T : Mask m → Mask m, (∀ A, #(T A) ≤ 8*l+4*n) ∧
       ∀ A B, #A + 2*s ≤ #B + 1 → #B + 2 ≤ #A + 2^n*(2*s) → Hit T A B := by
  classical
  induction n generalizing s l with
  | zero =>
      refine ⟨fun _ => ∅, by simp, ?_⟩
      intro A B lo hi
      rw [pow_zero,one_mul] at hi
      omega
  | succ n ih =>
      obtain ⟨S,hS,uS⟩ := oneScale hs (rules s l hs (le_refl _))
      have hnew : s*l ≤ 2*s*((l+1)/2) := by
        rw [mul_comm 2 s,mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨T,hT,uT⟩ := ih (s:=2*s) (l:=(l+1)/2) (by omega)
        (fun a b ha hab => rules a b ha (hnew.trans hab))
      refine ⟨fun A => S A ∪ T A, ?_, ?_⟩
      · intro A
        exact ((card_union_le _ _).trans (Nat.add_le_add (hS A) (hT A))).trans (by omega)
      · intro A B low high
        by_cases h : #B + 2 ≤ #A + 4*s
        · obtain ⟨i,hb,ha,hi⟩ := uS A B low h
          refine ⟨i,hb,ha,?_⟩
          simp only [mem_union]; tauto
        · rw [pow_succ,mul_assoc] at high
          obtain ⟨i,hb,ha,hi⟩ := uT A B (by omega) high
          refine ⟨i,hb,ha,?_⟩
          simp only [mem_union]; tauto

theorem gap_of_key {m t D l n : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (hd : 1 ≤ D)
    (hn : m+2 ≤ 2^n*D)
    (key : ((2 : ℝ) ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t ≤
     Real.exp (-(2 * m : ℝ))) :
    ∃ T : Mask m → Mask m, (∀ A, #(T A) ≤ 16*l+4*n) ∧
       ∀ A B, #A + D ≤ #B → Hit T A B := by
  let s := (D+1)/2
  have h : D*l ≤ s*(2*l) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold s;omega)
  have hrules (u v : ℕ) (hu : 1 ≤ u) (hl : s*(2*l) ≤ u*v) : Cut m u v := by
    apply cut_of_key (t:=t) hm ht hu
    refine le_trans ?_ key
    apply pow_le_pow_left₀ (by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    apply neg_le_neg
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.trans hl) (by positivity)
  obtain ⟨T,hT,hit⟩ := ladder (s:=s) (l:=2*l) (by unfold s;omega) hrules n
  refine ⟨T,fun A => (hT A).trans (by omega),?_⟩
  intro A B hab
  have hmB : #B ≤ m := by simpa using card_le_univ B
  have hlarge := hn.trans (Nat.mul_le_mul_left (2^n) (show D ≤ 2*s by unfold s;omega))
  exact hit A B (by unfold s;omega) (by omega)

theorem directedShort (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : Mask (k^30) → Mask (k^30),
      (∀ A, #(T A) ≤ 81*k^20) ∧
      ∀ A B, #A + k^25 ≤ #B → Hit T A B := by
  have hm : 3 ≤ k^30 := by
    have := Nat.pow_le_pow_left hk 30
    omega
  have hd : 2 ≤ k^25 := by
    have := Nat.pow_le_pow_left hk 25
    omega
  have hn : k^30+2 ≤ 2^(k^5)*k^25 := by
    have aux (n : ℕ) : n+1 ≤ 2^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ];omega
    refine le_trans ?_ (Nat.mul_le_mul_right _ (aux _))
    rw [Nat.add_mul,one_mul,← pow_add]
    change k^30 + 2 ≤ k^30 + k^25
    omega
  obtain ⟨T,hT,hit⟩ := gap_of_key hm (Nat.one_le_pow 15 k (by omega)) (by omega) hn (key_k hk)
  have hpow : 4 * k^5 ≤ k^20 := by
    calc
      _ ≤ k^15 * k^5 := Nat.mul_le_mul_right _ ((show 4 ≤ 2^15 by decide).trans
         (Nat.pow_le_pow_left hk 15))
      _ = k^20 := by rw [← pow_add]
  exact ⟨T,fun A => (hT A).trans (by omega),hit⟩

#print axioms ShortLists.gap_of_key
#print axioms ShortLists.directedShort
end ShortLists
