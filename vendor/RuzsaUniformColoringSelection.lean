import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Ruzsa uniform progressions: choosing positions from one set at a time

Section 1 of `results/ruzsa-uniform-progressions/coloring.md`.

We assign to each subset `A ⊆ [m]` a small set `T A` such that whenever `A ⊆ B` and
`B \ A` is large, `T A ∪ T B` meets `B \ A`.

The proof is the probabilistic argument of the written proof, carried out by counting.
For one size rule we sample a left family of lists, a right family of lists and an
orientation of the complete bipartite graph between their indices. A left index is good
for `X` if its list avoids `X` and it beats every right index whose list lies inside `X`.
The left lists and the orientation rows are sampled
together, so the event that no left index is good for `X` factors over the left indices
once the right family is fixed. This avoids the binomial lower tail.
-/

namespace RuzsaUniform.Coloring

open Finset

section Lists

variable {m l : ℕ}

/-- A list lies inside `S`. -/
def Inside (w : Fin l → Fin m) (S : Finset (Fin m)) : Prop := ∀ c, w c ∈ S

/-- A list avoids `S`. -/
def Outside (w : Fin l → Fin m) (S : Finset (Fin m)) : Prop := ∀ c, w c ∉ S

instance (w : Fin l → Fin m) (S : Finset (Fin m)) : Decidable (Inside w S) := by
  unfold Inside; infer_instance

instance (w : Fin l → Fin m) (S : Finset (Fin m)) : Decidable (Outside w S) := by
  unfold Outside; infer_instance

lemma card_inside (S : Finset (Fin m)) :
    #(univ.filter fun w : Fin l → Fin m => Inside w S) = #S ^ l := by
  have : (univ.filter fun w : Fin l → Fin m => Inside w S) = Fintype.piFinset fun _ => S := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]; rfl
  rw [this, Fintype.card_piFinset_const]

lemma card_outside (S : Finset (Fin m)) :
    #(univ.filter fun w : Fin l → Fin m => Outside w S) = (m - #S) ^ l := by
  have : (univ.filter fun w : Fin l → Fin m => Outside w S) =
      Fintype.piFinset fun _ => Sᶜ := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]; rfl
  rw [this, Fintype.card_piFinset_const, card_compl, Fintype.card_fin]

/-- Sum of an indicator over a finite type, as a cardinality. -/
lemma sum_ite_one {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℝ) else 0) = #(univ.filter p) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Number of families in which all members indexed by `S` lie inside `X`. -/
lemma card_inside_on {MR : ℕ} (X : Finset (Fin m)) (S : Finset (Fin MR)) :
    #(univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) =
      (#X ^ l) ^ #S * (m ^ l) ^ (MR - #S) := by
  classical
  have : (univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) =
      Fintype.piFinset fun j =>
        if j ∈ S then univ.filter (fun w : Fin l → Fin m => Inside w X) else univ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hj
      · simpa using h j hj
      · simp
    · intro h j hj
      have := h j
      rw [ite_eq_left hj] at this
      simpa using this
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite Finset.card]
  rw [Finset.prod_ite]
  simp only [card_inside, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
    simp

/-- Families with at least `t` members inside `X` are rare. -/
lemma card_many_inside {MR : ℕ} (X : Finset (Fin m)) (t : ℕ) :
    #(univ.filter fun b : Fin MR → Fin l → Fin m =>
        t ≤ #(univ.filter fun j => Inside (b j) X)) ≤
      MR.choose t * ((#X ^ l) ^ t * (m ^ l) ^ (MR - t)) := by
  classical
  calc _ ≤ #((powersetCard t (univ : Finset (Fin MR))).biUnion fun S =>
        univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) := by
        apply card_le_card
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hb
        simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
        refine ⟨S, ⟨subset_univ _, hcard⟩, fun j hj => ?_⟩
        have := hS hj
        simpa using this
    _ ≤ ∑ S ∈ powersetCard t (univ : Finset (Fin MR)),
        #(univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) :=
        card_biUnion_le
    _ = ∑ S ∈ powersetCard t (univ : Finset (Fin MR)), (#X ^ l) ^ t * (m ^ l) ^ (MR - t) := by
        apply sum_congr rfl
        intro S hS
        rw [mem_powersetCard] at hS
        rw [card_inside_on, hS.2]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end Lists

section Rules

variable {m l : ℕ}

/-- Left index `i` is good for `X`: its list avoids `X` and it beats every right index whose
list lies inside `X`. -/
def GoodL {ML MR : ℕ} (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
    (o : Fin ML → Fin MR → Bool) (X : Finset (Fin m)) (i : Fin ML) : Prop :=
  Outside (a i) X ∧ ∀ j, Inside (b j) X → o i j = true

instance {ML MR : ℕ} (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
    (o : Fin ML → Fin MR → Bool) (X : Finset (Fin m)) (i : Fin ML) :
    Decidable (GoodL a b o X i) := by unfold GoodL; infer_instance

/-- Decidability instances do not matter in an indicator. -/
lemma ite_inst {p : Prop} (i₁ i₂ : Decidable p) (a b : ℝ) :
    @ite ℝ p i₁ a b = @ite ℝ p i₂ a b := by
  rw [Subsingleton.elim i₁ i₂]

/-- Indicator sums over a pi type factor. -/
lemma sum_pi_boole {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (Q : ι → κ → Prop)
    [∀ i x, Decidable (Q i x)] :
    (∑ r : ι → κ, if ∀ i, Q i (r i) then (1 : ℝ) else 0) =
      ∏ i, ∑ x : κ, if Q i x then (1 : ℝ) else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  rw [Fintype.prod_boole]

lemma sum_bool_imp (P : Prop) [Decidable P] :
    (∑ x : Bool, if (P → x = true) then (1 : ℝ) else 0) = if P then 1 else 2 := by
  by_cases hP : P <;> simp [hP]

/-- Orientation rows beating a given set of right indices. -/
lemma sum_rows {MR : ℕ} (P : Fin MR → Prop) [DecidablePred P] :
    (∑ r : Fin MR → Bool, if ∀ j, P j → r j = true then (1 : ℝ) else 0) =
      2 ^ #(univ.filter fun j => ¬ P j) := by
  have h := sum_pi_boole (fun j (x : Bool) => P j → x = true)
  simp only [sum_bool_imp] at h
  rw [Finset.prod_ite] at h
  simp only [prod_const_one, prod_const, one_mul] at h
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
  exact ite_inst _ _ _ _

/-- The count for one left index, for a fixed right family. -/
lemma sum_one_left {MR : ℕ} (b : Fin MR → Fin l → Fin m) (X : Finset (Fin m)) :
    (∑ w : Fin l → Fin m, ∑ r : Fin MR → Bool,
      if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0) =
      (m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) := by
  have h1 : ∀ w : Fin l → Fin m, ∀ r : Fin MR → Bool,
      (if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0) =
      1 - (if Outside w X then (1 : ℝ) else 0) *
        (if ∀ j, Inside (b j) X → r j = true then (1 : ℝ) else 0) := by
    intro w r
    rw [ite_zero_mul_ite_zero, one_mul]
    split_ifs <;> simp_all
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const, nsmul_eq_mul,
    mul_one]
  rw [← Finset.sum_mul_sum, sum_ite_one, card_outside, sum_rows]
  push_cast
  ring

/-- The count of left families and orientations with no good left index, for a fixed right
family. -/
lemma sum_no_good {ML MR : ℕ} (b : Fin MR → Fin l → Fin m) (X : Finset (Fin m)) :
    (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
      if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) =
      ((m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X)) ^ ML := by
  rw [← sum_one_left b X]
  have h1 : ∀ a : Fin ML → Fin l → Fin m,
      (∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) =
      ∏ i, ∑ r : Fin MR → Bool,
        if ¬ (Outside (a i) X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0 := by
    intro a
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) (sum_pi_boole (fun i (r : Fin MR → Bool) =>
      ¬ (Outside (a i) X ∧ ∀ j, Inside (b j) X → r j = true)))
    exact ite_inst _ _ _ _
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin ML) (w : Fin l → Fin m) => ∑ r : Fin MR → Bool,
        if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0)]
  simp

/-- With fewer than `t` right lists inside `X`, one left index fails with probability at
most `1 - ((m - |X|)/m)^l / 2^(t-1)`. -/
lemma one_left_le {MR t : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (b : Fin MR → Fin l → Fin m)
    (X : Finset (Fin m)) (hb : #(univ.filter fun j => Inside (b j) X) < t) :
    (m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) ≤
      (m : ℝ) ^ l * 2 ^ MR * (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin MR))) (fun j => Inside (b j) X)
  rw [card_univ, Fintype.card_fin] at hsplit
  set A := #(univ.filter fun j => Inside (b j) X)
  set B := #(univ.filter fun j => ¬ Inside (b j) X)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (2 : ℝ) ^ MR = 2 ^ B * 2 ^ A := by rw [← pow_add, ← hsplit, add_comm]
  have h3 : (2 : ℝ) ^ A ≤ 2 ^ (t - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l = ((m - #X : ℕ) : ℝ) ^ l := by
    rw [div_pow, div_mul_cancel₀]; positivity
  have h5 : (0 : ℝ) ≤ ((m - #X : ℕ) : ℝ) ^ l * 2 ^ B := by positivity
  have h6 : ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) * ((m : ℝ) ^ l * 2 ^ MR) ≤
      ((m - #X : ℕ) : ℝ) ^ l * 2 ^ B := by
    rw [h2, ← h4]
    have : (0 : ℝ) < 2 ^ (t - 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ this]
    have h7 : (0 : ℝ) ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B := by positivity
    calc ((m - #X : ℕ) / (m : ℝ)) ^ l * ((m : ℝ) ^ l * (2 ^ B * 2 ^ A))
        = ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B * 2 ^ A := by ring
      _ ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B * 2 ^ (t - 1) :=
        mul_le_mul_of_nonneg_left h3 h7
  nlinarith

lemma rho_le_one (hm : 0 < m) (t : ℕ) (X : Finset (Fin m)) :
    ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) ≤ 1 := by
  have hX : #X ≤ m := by
    calc #X ≤ #(univ : Finset (Fin m)) := card_le_univ X
      _ = m := by simp
  have h1 : ((m - #X : ℕ) / (m : ℝ)) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast Nat.sub_le m #X
  have h2 : ((m - #X : ℕ) / (m : ℝ)) ^ l ≤ 1 := pow_le_one₀ (by positivity) h1
  have h3 : (1 : ℝ) ≤ 2 ^ (t - 1) := one_le_pow₀ (by norm_num)
  calc _ ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l := div_le_self (by positivity) h3
    _ ≤ 1 := h2

/-- The bad event for one set `X`: no left index is good. -/
lemma sum_badL_le {ML MR t : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (X : Finset (Fin m)) :
    (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
      ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR * ((2 : ℝ) ^ MR) ^ ML *
        ((MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
          (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML) := by
  set ρ := ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) with hρ
  have hρ1 : 0 ≤ 1 - ρ := by have := rho_le_one (l := l) hm t X; rw [hρ]; linarith
  set C := ((m : ℝ) ^ l) ^ ML * ((2 : ℝ) ^ MR) ^ ML with hC
  set Dd := ((m : ℝ) ^ l * 2 ^ MR * (1 - ρ)) ^ ML with hDd'
  have hDd : 0 ≤ Dd := by positivity
  rw [Finset.sum_comm]
  have hb : ∀ b : Fin MR → Fin l → Fin m,
      (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
        if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
      (if t ≤ #(univ.filter fun j => Inside (b j) X) then (1 : ℝ) else 0) * C + Dd := by
    intro b
    split_ifs with hbig
    · have : (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
          if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
          ∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro o _
        split_ifs <;> norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Fintype.card_bool, Finset.prod_const, nsmul_eq_mul, mul_one] at this
      calc _ ≤ _ := this
        _ = 1 * C + 0 := by rw [hC]; push_cast; ring
        _ ≤ 1 * C + Dd := by linarith
    · rw [sum_no_good b X]
      have := one_left_le (MR := MR) hm ht b X (by omega)
      have h0 : (0 : ℝ) ≤ (m : ℝ) ^ l * 2 ^ MR -
          ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) := by
        rw [← sum_one_left b X]
        apply Finset.sum_nonneg; intro w _
        apply Finset.sum_nonneg; intro r _
        split_ifs <;> norm_num
      calc _ ≤ Dd := pow_le_pow_left₀ h0 this ML
        _ = 0 * C + Dd := by ring
  calc _ ≤ ∑ b : Fin MR → Fin l → Fin m,
        ((if t ≤ #(univ.filter fun j => Inside (b j) X) then (1 : ℝ) else 0) * C + Dd) :=
        Finset.sum_le_sum fun b _ => hb b
    _ = #(univ.filter fun b : Fin MR → Fin l → Fin m =>
          t ≤ #(univ.filter fun j => Inside (b j) X)) * C +
          ((m : ℝ) ^ l) ^ MR * Dd := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ite_one]
        simp [Finset.card_univ, Fintype.card_pi]
    _ ≤ (MR.choose t * ((#X ^ l) ^ t * (m ^ l) ^ (MR - t)) : ℕ) * C +
          ((m : ℝ) ^ l) ^ MR * Dd := by
        gcongr
        exact_mod_cast card_many_inside X t
    _ = _ := by
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        have hsecond : ((m : ℝ) ^ l) ^ MR * Dd = ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR *
            ((2 : ℝ) ^ MR) ^ ML * (1 - ρ) ^ ML := by
          rw [hDd', mul_pow, mul_pow]; ring
        rcases Nat.lt_or_ge MR t with hlt | hle
        · rw [Nat.choose_eq_zero_of_lt hlt, hsecond]
          push_cast
          ring
        · have e1 : ((m : ℝ) ^ l) ^ MR = ((m : ℝ) ^ l) ^ (MR - t) * ((m : ℝ) ^ l) ^ t := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          have e2 : ((#X : ℝ) / m) ^ (l * t) * ((m : ℝ) ^ l) ^ t = ((#X : ℝ) ^ l) ^ t := by
            rw [pow_mul, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
          have key : ((#X : ℝ) ^ l) ^ t * ((m : ℝ) ^ l) ^ (MR - t) =
              ((m : ℝ) ^ l) ^ MR * ((#X : ℝ) / m) ^ (l * t) := by
            rw [e1, ← e2]; ring
          rw [hsecond]
          push_cast
          rw [key, hC]
          ring

lemma sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] (S : Finset δ)
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ x ∈ S, F a b c x) = ∑ x ∈ S, ∑ a, ∑ b, ∑ c, F a b c x := by
  calc _ = ∑ a, ∑ b, ∑ x ∈ S, ∑ c, F a b c x := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          exact Finset.sum_comm
    _ = ∑ a, ∑ x ∈ S, ∑ b, ∑ c, F a b c x := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Existence of a good outcome: for every `X` with `|X| ≤ x₀` a good left index, and for
every `Y` with `|Y| ≤ y₀` a good right index. -/
theorem exists_good_outcome {ML MR t x₀ y₀ : ℕ} (hm : 0 < m) (ht : 1 ≤ t) {εL εR : ℝ}
    (hεL0 : 0 ≤ εL) (hεR0 : 0 ≤ εR)
    (hL : ∀ X : Finset (Fin m), #X ≤ x₀ →
      (MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
        (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML ≤ εL)
    (hR : ∀ Y : Finset (Fin m), #Y ≤ y₀ →
      (ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
        (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR ≤ εR)
    (hε : 2 ^ m * (εL + εR) < 1) :
    ∃ (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m) (o : Fin ML → Fin MR → Bool),
      (∀ X : Finset (Fin m), #X ≤ x₀ → ∃ i, GoodL a b o X i) ∧
      (∀ Y : Finset (Fin m), #Y ≤ y₀ → ∃ j, GoodL b a (fun j i => !o i j) Y j) := by
  by_contra hcon
  push Not at hcon
  set SX := (univ : Finset (Finset (Fin m))).filter fun X => #X ≤ x₀
  set SY := (univ : Finset (Finset (Fin m))).filter fun Y => #Y ≤ y₀
  set Ω := ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR * ((2 : ℝ) ^ MR) ^ ML with hΩ
  have hΩpos : 0 < Ω := by positivity
  -- the transpose-negate equivalence on orientations
  let e : (Fin ML → Fin MR → Bool) ≃ (Fin MR → Fin ML → Bool) :=
    { toFun := fun o j i => !o i j
      invFun := fun o' i j => !o' j i
      left_inv := fun o => by funext i j; simp
      right_inv := fun o' => by funext j i; simp }
  -- pointwise: some bad event happens
  have hpt : ∀ (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
      (o : Fin ML → Fin MR → Bool),
      (1 : ℝ) ≤ (∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
        ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
    intro a b o
    have hn0 : ∀ (s : Finset (Finset (Fin m))) (P : Finset (Fin m) → Prop) [DecidablePred P],
        0 ≤ ∑ X ∈ s, if P X then (1 : ℝ) else 0 := by
      intro s P _; apply Finset.sum_nonneg; intro X _; split_ifs <;> norm_num
    by_cases hXall : ∀ X : Finset (Fin m), #X ≤ x₀ → ∃ i, GoodL a b o X i
    · obtain ⟨Y, hY, hbad⟩ := hcon a b o hXall
      have h1 : (1 : ℝ) ≤ ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
        have hmem : Y ∈ SY := by simp [SY, hY]
        have := Finset.single_le_sum
          (f := fun Y => if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0)
          (fun Y _ => by split_ifs <;> norm_num) hmem
        have hb' : ∀ j, ¬ GoodL b a (e o) Y j := hbad
        simpa [hb'] using this
      linarith [hn0 SX (fun X => ∀ i, ¬ GoodL a b o X i)]
    · push Not at hXall
      obtain ⟨X, hX, hbad⟩ := hXall
      have h1 : (1 : ℝ) ≤ ∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0 := by
        have hmem : X ∈ SX := by simp [SX, hX]
        have := Finset.single_le_sum (f := fun X => if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0)
          (fun X _ => by split_ifs <;> norm_num) hmem
        simpa [hbad] using this
      linarith [hn0 SY (fun Y => ∀ j, ¬ GoodL b a (e o) Y j)]
  -- left bad sums
  have hXsum : ∀ X ∈ SX, (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤ Ω * εL := by
    intro X hX
    have hX' : #X ≤ x₀ := by simpa [SX] using hX
    calc _ ≤ _ := sum_badL_le (ML := ML) (MR := MR) hm ht X
      _ ≤ Ω * εL := by rw [hΩ]; gcongr; exact hL X hX'
  -- right bad sums, by symmetry
  have hYsum : ∀ Y ∈ SY, (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) ≤
      Ω * εR := by
    intro Y hY
    have hY' : #Y ≤ y₀ := by simpa [SY] using hY
    have hre : (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
        ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) =
        ∑ b : Fin MR → Fin l → Fin m, ∑ a : Fin ML → Fin l → Fin m,
          ∑ o' : Fin MR → Fin ML → Bool, if ∀ j, ¬ GoodL b a o' Y j then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      exact Equiv.sum_comp e (fun o' => if ∀ j, ¬ GoodL b a o' Y j then (1 : ℝ) else 0)
    rw [hre]
    calc _ ≤ _ := sum_badL_le (ML := MR) (MR := ML) hm ht Y
      _ = Ω * ((ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
            (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR) := by
          rw [hΩ]; ring
      _ ≤ Ω * εR := by gcongr; exact hR Y hY'
  -- sum everything
  have hcardS : ∀ (P : Finset (Fin m) → Prop) [DecidablePred P],
      (#((univ : Finset (Finset (Fin m))).filter P) : ℝ) ≤ 2 ^ m := by
    intro P _
    have := card_le_univ ((univ : Finset (Finset (Fin m))).filter P)
    simp only [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  have htot : Ω ≤ Ω * (2 ^ m * (εL + εR)) := by
    calc Ω = ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
          ∑ o : Fin ML → Fin MR → Bool, (1 : ℝ) := by
          simp [hΩ, Finset.card_univ, Fintype.card_pi]
          ring
      _ ≤ ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
          ∑ o : Fin ML → Fin MR → Bool,
            ((∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
              ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          apply Finset.sum_le_sum; intro o _
          exact hpt a b o
      _ = (∑ X ∈ SX, ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
            ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
          ∑ Y ∈ SY, ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
            ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
          simp only [Finset.sum_add_distrib]
          rw [sum_comm4, sum_comm4]
      _ ≤ (∑ X ∈ SX, Ω * εL) + ∑ Y ∈ SY, Ω * εR := by
          gcongr with X hX Y hY
          · exact hXsum X hX
          · exact hYsum Y hY
      _ = #SX * (Ω * εL) + #SY * (Ω * εR) := by simp
      _ ≤ 2 ^ m * (Ω * εL) + 2 ^ m * (Ω * εR) := by
          gcongr
          · exact hcardS _
          · exact hcardS _
      _ = Ω * (2 ^ m * (εL + εR)) := by ring
  have : Ω * (2 ^ m * (εL + εR)) < Ω := by
    calc Ω * (2 ^ m * (εL + εR)) < Ω * 1 := mul_lt_mul_of_pos_left hε hΩpos
      _ = Ω := mul_one Ω
  linarith

/-- A rule from a good outcome. -/
theorem exists_rule_of_eps {t x₀ y₀ ML MR : ℕ} (hm : 0 < m) (ht : 1 ≤ t) {εL εR : ℝ}
    (hεL0 : 0 ≤ εL) (hεR0 : 0 ≤ εR)
    (hL : ∀ X : Finset (Fin m), #X ≤ x₀ →
      (MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
        (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML ≤ εL)
    (hR : ∀ Y : Finset (Fin m), #Y ≤ y₀ →
      (ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
        (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR ≤ εR)
    (hε : 2 ^ m * (εL + εR) < 1) :
    ∃ L R : Finset (Fin m) → Finset (Fin m),
      (∀ X, #(L X) ≤ l) ∧ (∀ Y, #(R Y) ≤ l) ∧
      (∀ X, #X ≤ x₀ → Disjoint (L X) X) ∧ (∀ Y, #Y ≤ y₀ → Disjoint (R Y) Y) ∧
      (∀ X Y, #X ≤ x₀ → #Y ≤ y₀ → ¬ (L X ⊆ Y ∧ R Y ⊆ X)) := by
  classical
  obtain ⟨a, b, o, hX, hY⟩ :=
    exists_good_outcome (ML := ML) (MR := MR) hm ht hεL0 hεR0 hL hR hε
  let L : Finset (Fin m) → Finset (Fin m) := fun X =>
    if h : ∃ i, GoodL a b o X i then univ.image (a (Classical.choose h)) else ∅
  let R : Finset (Fin m) → Finset (Fin m) := fun Y =>
    if h : ∃ j, GoodL b a (fun j i => !o i j) Y j then univ.image (b (Classical.choose h))
    else ∅
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_⟩
  · intro X; simp only [L]; split_ifs
    · exact (card_image_le).trans (by simp)
    · simp
  · intro Y; simp only [R]; split_ifs
    · exact (card_image_le).trans (by simp)
    · simp
  · intro X hXs
    have h := hX X hXs
    simp only [L, dite_eq_left h]
    rw [Finset.disjoint_left]
    intro z hz hzX
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
    exact (Classical.choose_spec h).1 c hzX
  · intro Y hYs
    have h := hY Y hYs
    simp only [R, dite_eq_left h]
    rw [Finset.disjoint_left]
    intro z hz hzY
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
    exact (Classical.choose_spec h).1 c hzY
  · intro X Y hXs hYs ⟨hLY, hRX⟩
    have hx := hX X hXs
    have hy := hY Y hYs
    simp only [L, R, dite_eq_left hx, dite_eq_left hy] at hLY hRX
    set i := Classical.choose hx
    set j := Classical.choose hy
    have hi := Classical.choose_spec hx
    have hj := Classical.choose_spec hy
    have hin1 : Inside (a i) Y := fun c => hLY (Finset.mem_image_of_mem _ (mem_univ c))
    have hin2 : Inside (b j) X := fun c => hRX (Finset.mem_image_of_mem _ (mem_univ c))
    have e1 := hi.2 j hin2
    have e2 := hj.2 i hin1
    simp only [Bool.not_eq_true'] at e2
    exact absurd (e1.symm.trans e2) (by simp)

/-! ### Numeric conditions -/

lemma one_sub_pow_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(x * n)) := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-(x * n)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The sample sizes. -/
def sampleSize (m l t z : ℕ) : ℕ := 2 ^ t * m * (m ^ l / (m - z) ^ l + 1)

lemma sampleSize_ge {m l t z : ℕ} (hz : z < m) :
    (2 ^ t * m : ℝ) * ((m : ℝ) / (m - z : ℕ)) ^ l ≤ sampleSize m l t z := by
  unfold sampleSize
  have hpos : (0 : ℝ) < ((m - z : ℕ) : ℝ) ^ l := by
    have : 0 < m - z := by omega
    exact pow_pos (by exact_mod_cast this) l
  push_cast
  rw [div_pow]
  gcongr
  have := Nat.lt_div_mul_add (a := m ^ l) (b := (m - z) ^ l) (pow_pos (by omega) l)
  rw [div_le_iff₀ hpos]
  have h2 : ((m ^ l : ℕ) : ℝ) < ((m ^ l / (m - z) ^ l : ℕ) : ℝ) * ((m - z) ^ l : ℕ) +
      ((m - z) ^ l : ℕ) := by exact_mod_cast this
  push_cast at h2
  nlinarith

lemma sampleSize_le {m l t z : ℕ} (hz : z < m) :
    (sampleSize m l t z : ℝ) ≤ 2 * (2 ^ t * m) * ((m : ℝ) / (m - z : ℕ)) ^ l := by
  unfold sampleSize
  have hpos : 0 < (m - z) ^ l := by
    have : 0 < m - z := by omega
    positivity
  have hge : 1 ≤ m ^ l / (m - z) ^ l :=
    (Nat.one_le_div_iff hpos).mpr (Nat.pow_le_pow_left (Nat.sub_le m z) l)
  have hdiv : ((m ^ l / (m - z) ^ l : ℕ) : ℝ) ≤ ((m : ℝ) / (m - z : ℕ)) ^ l := by
    rw [div_pow]
    have := Nat.cast_div_le (α := ℝ) (m := m ^ l) (n := (m - z) ^ l)
    push_cast at this
    exact this
  have h1 : ((m ^ l / (m - z) ^ l : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) / (m - z : ℕ)) ^ l := by
    have : (1 : ℝ) ≤ ((m ^ l / (m - z) ^ l : ℕ) : ℝ) := by exact_mod_cast hge
    linarith
  push_cast
  have h0 : (0 : ℝ) ≤ 2 ^ t * m := by positivity
  calc (2 : ℝ) ^ t * m * (((m ^ l / (m - z) ^ l : ℕ) : ℝ) + 1) ≤
      2 ^ t * m * (2 * ((m : ℝ) / (m - z : ℕ)) ^ l) := by
        gcongr
    _ = _ := by ring

/-- One side of the numeric condition. -/
lemma side_bound {t x₀ y₀ D : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (hD : 1 ≤ D)
    (hxy : x₀ + y₀ + D ≤ m)
    (hkey : ((2 : ℝ) ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t ≤
      Real.exp (-(2 * m : ℝ)))
    (X : Finset (Fin m)) (hX : #X ≤ x₀) :
    ((sampleSize m l t y₀).choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
      (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ (sampleSize m l t x₀) ≤
      2 * Real.exp (-(2 * m : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : y₀ < m := by omega
  have hx : x₀ < m := by omega
  have hmy : (0 : ℝ) < ((m - y₀ : ℕ) : ℝ) := by
    have : 0 < m - y₀ := by omega
    exact_mod_cast this
  -- first term
  have hratio : (x₀ : ℝ) / (m - y₀ : ℕ) ≤ 1 - (D : ℝ) / m := by
    rw [div_le_iff₀ hmy]
    have e : ((m - y₀ : ℕ) : ℝ) = (m : ℝ) - y₀ := by rw [Nat.cast_sub hy.le]
    rw [e]
    have hxyR : (x₀ : ℝ) + y₀ + D ≤ m := by exact_mod_cast hxy
    have : (D : ℝ) / m * ((m : ℝ) - y₀) ≤ D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
      have : (0 : ℝ) ≤ y₀ := by positivity
      nlinarith
    nlinarith
  have hD1 : (D : ℝ) / m ≤ 1 := by
    rw [div_le_one hmR]; exact_mod_cast (show D ≤ m by omega)
  have hfirst : ((sampleSize m l t y₀).choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) ≤
      Real.exp (-(2 * m : ℝ)) := by
    have hc : ((sampleSize m l t y₀).choose t : ℝ) ≤ (sampleSize m l t y₀ : ℝ) ^ t := by
      exact_mod_cast Nat.choose_le_pow _ _
    have hXm : ((#X : ℝ) / m) ^ l ≤ ((x₀ : ℝ) / m) ^ l := by
      gcongr
    have hbase : (sampleSize m l t y₀ : ℝ) * ((#X : ℝ) / m) ^ l ≤
        2 ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m)) := by
      calc (sampleSize m l t y₀ : ℝ) * ((#X : ℝ) / m) ^ l
          ≤ (2 * (2 ^ t * m) * ((m : ℝ) / (m - y₀ : ℕ)) ^ l) * ((x₀ : ℝ) / m) ^ l := by
            gcongr
            exact sampleSize_le hy
        _ = 2 ^ (t + 1) * m * ((x₀ : ℝ) / (m - y₀ : ℕ)) ^ l := by
            have : (m : ℝ) / (m - y₀ : ℕ) * ((x₀ : ℝ) / m) = (x₀ : ℝ) / (m - y₀ : ℕ) := by
              field_simp
            rw [← this, mul_pow]; ring
        _ ≤ 2 ^ (t + 1) * m * (1 - (D : ℝ) / m) ^ l := by
            gcongr
        _ ≤ 2 ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m)) := by
            gcongr
            have := one_sub_pow_le_exp (x := (D : ℝ) / m) (by positivity) hD1 l
            calc _ ≤ _ := this
              _ = _ := by congr 1; ring
    calc ((sampleSize m l t y₀).choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t)
        ≤ (sampleSize m l t y₀ : ℝ) ^ t * (((#X : ℝ) / m) ^ l) ^ t := by
          rw [← pow_mul]; gcongr
      _ = ((sampleSize m l t y₀ : ℝ) * ((#X : ℝ) / m) ^ l) ^ t := by rw [mul_pow]
      _ ≤ (2 ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t := by gcongr
      _ ≤ _ := hkey
  -- second term
  have hsecond : (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ (sampleSize m l t x₀) ≤
      Real.exp (-(2 * m : ℝ)) := by
    have hρ1 := rho_le_one (l := l) hm t X
    have hmono : ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) ≤
        ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) := by
      gcongr
    calc _ ≤ (1 - ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ (sampleSize m l t x₀) := by
          apply pow_le_pow_left₀ (by linarith) (by linarith)
      _ ≤ Real.exp (-(((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) * sampleSize m l t x₀)) :=
          one_sub_pow_le_exp (by positivity) (le_trans hmono hρ1) _
      _ ≤ Real.exp (-(2 * m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hge := sampleSize_ge (l := l) (t := t) hx
          have hmx : (0 : ℝ) < ((m - x₀ : ℕ) : ℝ) := by
            have : 0 < m - x₀ := by omega
            exact_mod_cast this
          have hprod : ((m - x₀ : ℕ) / (m : ℝ)) ^ l * ((m : ℝ) / (m - x₀ : ℕ)) ^ l = 1 := by
            rw [← mul_pow, div_mul_div_comm, mul_comm, div_self (by positivity), one_pow]
          have h2t : (2 : ℝ) ^ t = 2 * 2 ^ (t - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hpos2 : (0 : ℝ) < 2 ^ (t - 1) := by positivity
          have : 2 * (m : ℝ) ≤ ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) *
              sampleSize m l t x₀ := by
            calc 2 * (m : ℝ) = ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) *
                ((2 ^ t * m : ℝ) * ((m : ℝ) / (m - x₀ : ℕ)) ^ l) := by
                  have e : ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) *
                      ((2 ^ t * m : ℝ) * ((m : ℝ) / (m - x₀ : ℕ)) ^ l) =
                      (((m - x₀ : ℕ) / (m : ℝ)) ^ l * ((m : ℝ) / (m - x₀ : ℕ)) ^ l) *
                        (2 ^ t / 2 ^ (t - 1)) * m := by ring
                  rw [e, hprod, h2t, mul_div_cancel_right₀ _ hpos2.ne']; ring
              _ ≤ _ := by gcongr
          linarith
  linarith

end Rules

section Final

/-- A rule from explicit numeric conditions. -/
theorem exists_rule {m l t D x₀ y₀ : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (hD : 1 ≤ D)
    (hxy : x₀ + y₀ + D ≤ m)
    (hkey : ((2 : ℝ) ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t ≤
      Real.exp (-(2 * m : ℝ))) :
    ∃ L R : Finset (Fin m) → Finset (Fin m),
      (∀ X, #(L X) ≤ l) ∧ (∀ Y, #(R Y) ≤ l) ∧
      (∀ X, #X ≤ x₀ → Disjoint (L X) X) ∧ (∀ Y, #Y ≤ y₀ → Disjoint (R Y) Y) ∧
      (∀ X Y, #X ≤ x₀ → #Y ≤ y₀ → ¬ (L X ⊆ Y ∧ R Y ⊆ X)) := by
  have hm0 : 0 < m := by omega
  have hxy' : y₀ + x₀ + D ≤ m := by omega
  refine exists_rule_of_eps (ML := sampleSize m l t x₀) (MR := sampleSize m l t y₀) hm0 ht
    (εL := 2 * Real.exp (-(2 * m : ℝ))) (εR := 2 * Real.exp (-(2 * m : ℝ)))
    (by positivity) (by positivity)
    (fun X hX => side_bound hm0 ht hD hxy hkey X hX)
    (fun Y hY => side_bound hm0 ht hD hxy' hkey Y hY) ?_
  -- `2^m * 4 e^{-2m} < 1`
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : (2 : ℝ) ^ m * Real.exp (-(2 * m : ℝ)) ≤ (1 / 2) ^ m := by
    have : Real.exp (-(2 * m : ℝ)) = (Real.exp (-2)) ^ m := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [this, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
    rw [this]
    have h4 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have h2 : ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  nlinarith

/-- The parameters at scale `k`: `m = k^30` blocks, gap `k^25`, lists of length `5 k^20`,
threshold `t = k^15`. -/
lemma key_k {k : ℕ} (hk : 2 ≤ k) :
    ((2 : ℝ) ^ (k ^ 15 + 1) * ((k ^ 30 : ℕ) : ℝ) *
      Real.exp (-(((k ^ 25 : ℕ) : ℝ) * ((5 * k ^ 20 : ℕ) : ℝ) / ((k ^ 30 : ℕ) : ℝ)))) ^ (k ^ 15) ≤
      Real.exp (-(2 * ((k ^ 30 : ℕ) : ℝ))) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set t : ℕ := k ^ 15 with ht
  have hDl : ((k ^ 25 : ℕ) : ℝ) * ((5 * k ^ 20 : ℕ) : ℝ) / ((k ^ 30 : ℕ) : ℝ) = 5 * t := by
    rw [ht]; push_cast
    field_simp
  rw [hDl]
  -- `2^(t+1) ≤ e^(t+1)` and `k^30 ≤ e^(30 k) ≤ e^(2t - 1)`
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ (t + 1) ≤ Real.exp (t + 1) := by
    calc (2 : ℝ) ^ (t + 1) ≤ Real.exp 1 ^ (t + 1) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp (t + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hkexp : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have hnat : 30 * k + 1 ≤ 2 * t := by
    have : 2 ^ 14 ≤ k ^ 14 := Nat.pow_le_pow_left hk 14
    have : t = k * k ^ 14 := by rw [ht]; ring
    nlinarith
  have hnatR : (30 * k : ℝ) + 1 ≤ 2 * t := by exact_mod_cast hnat
  have h3 : ((k ^ 30 : ℕ) : ℝ) ≤ Real.exp (2 * t - 1) := by
    calc ((k ^ 30 : ℕ) : ℝ) = (k : ℝ) ^ 30 := by push_cast; ring
      _ ≤ Real.exp k ^ 30 := pow_le_pow_left₀ hk0.le hkexp 30
      _ = Real.exp (30 * k) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (2 * t - 1) := Real.exp_le_exp.mpr (by linarith)
  have hbase : (2 : ℝ) ^ (t + 1) * ((k ^ 30 : ℕ) : ℝ) * Real.exp (-(5 * t)) ≤
      Real.exp (-(2 * t)) := by
    calc (2 : ℝ) ^ (t + 1) * ((k ^ 30 : ℕ) : ℝ) * Real.exp (-(5 * t))
        ≤ Real.exp (t + 1) * Real.exp (2 * t - 1) * Real.exp (-(5 * t)) := by gcongr
      _ = Real.exp (-(2 * t)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc _ ≤ Real.exp (-(2 * t)) ^ t := pow_le_pow_left₀ (by positivity) hbase t
    _ = Real.exp (-(2 * ((k ^ 30 : ℕ) : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [ht]; push_cast; ring

/-- **Selection lemma** at scale `k`: sets `T A` of size at most `10 k^25` such that
`T A ∪ T B` meets `B \ A` whenever `A ⊆ B` and `|B \ A| ≥ 2 k^25`. -/
theorem selection (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : Finset (Fin (k ^ 30)) → Finset (Fin (k ^ 30)),
      (∀ A, #(T A) ≤ 10 * k ^ 25) ∧
      ∀ A B, A ⊆ B → 2 * k ^ 25 ≤ #(B \ A) → ((B \ A) ∩ (T A ∪ T B)).Nonempty := by
  classical
  set m := k ^ 30 with hm
  set D := k ^ 25 with hD
  set l := 5 * k ^ 20 with hl
  have hk5 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hmD : m = k ^ 5 * D := by rw [hm, hD]; ring
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hm3 : 3 ≤ m := by
    have : 2 ^ 30 ≤ k ^ 30 := Nat.pow_le_pow_left hk 30
    omega
  have hrule : ∀ p : Fin (k ^ 5), ∃ L R : Finset (Fin m) → Finset (Fin m),
      (∀ X, #(L X) ≤ l) ∧ (∀ Y, #(R Y) ≤ l) ∧
      (∀ X, #X ≤ p.1 * D → Disjoint (L X) X) ∧
      (∀ Y, #Y ≤ m - (p.1 + 1) * D → Disjoint (R Y) Y) ∧
      (∀ X Y, #X ≤ p.1 * D → #Y ≤ m - (p.1 + 1) * D → ¬ (L X ⊆ Y ∧ R Y ⊆ X)) := by
    intro p
    have hp : (p.1 + 1) * D ≤ m := by
      rw [hmD]; exact Nat.mul_le_mul_right _ p.2
    exact exists_rule (l := l) (t := k ^ 15) hm3 (Nat.one_le_pow _ _ (by omega)) hD1
      (by rw [Nat.add_mul] at hp ⊢; omega) (key_k hk)
  choose L R hLc hRc hLd hRd hLR using hrule
  refine ⟨fun A => univ.biUnion fun p => L p A ∪ R p Aᶜ, ?_, ?_⟩
  · intro A
    calc #(univ.biUnion fun p => L p A ∪ R p Aᶜ) ≤ ∑ p : Fin (k ^ 5), #(L p A ∪ R p Aᶜ) :=
          card_biUnion_le
      _ ≤ ∑ _p : Fin (k ^ 5), 2 * l := by
          apply sum_le_sum; intro p _
          calc #(L p A ∪ R p Aᶜ) ≤ #(L p A) + #(R p Aᶜ) := card_union_le _ _
            _ ≤ 2 * l := by have := hLc p A; have := hRc p Aᶜ; omega
      _ = 10 * k ^ 25 := by simp [hl]; ring
  · intro A B hAB hgap
    have hsd : #(B \ A) = #B - #A := card_sdiff_of_subset hAB
    have hB : #B ≤ m := by
      calc #B ≤ #(univ : Finset (Fin m)) := card_le_univ B
        _ = m := by simp
    have hAB' : #A + 2 * D ≤ #B := by omega
    set p := (#A + D - 1) / D with hp
    have hdm := Nat.div_add_mod (#A + D - 1) D
    have hmod := Nat.mod_lt (#A + D - 1) (show 0 < D by omega)
    have h1 : p * D + (#A + D - 1) % D = #A + D - 1 := by rw [mul_comm]; exact hdm
    have hpA : #A ≤ p * D := by omega
    have hpA' : p * D ≤ #A + D - 1 := by omega
    have hpk : p < k ^ 5 := by
      by_contra hcon
      push Not at hcon
      have : k ^ 5 * D ≤ p * D := Nat.mul_le_mul_right _ hcon
      omega
    have hBc : #Bᶜ ≤ m - (p + 1) * D := by
      rw [card_compl, Fintype.card_fin]
      rw [Nat.add_mul]
      omega
    have := hLR ⟨p, hpk⟩ A Bᶜ hpA hBc
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply this
    constructor
    · intro z hz
      rw [mem_compl]
      intro hzB
      have hzA : z ∉ A := Finset.disjoint_left.mp (hLd ⟨p, hpk⟩ A hpA) hz
      have : z ∈ (B \ A) ∩ ((univ.biUnion fun p => L p A ∪ R p Aᶜ) ∪
          (univ.biUnion fun p => L p B ∪ R p Bᶜ)) := by
        simp only [mem_inter, mem_sdiff, mem_union, mem_biUnion, mem_univ, true_and]
        exact ⟨⟨hzB, hzA⟩, Or.inl ⟨⟨p, hpk⟩, Or.inl hz⟩⟩
      rw [hne] at this
      simp at this
    · intro z hz
      by_contra hzA
      have hzB : z ∈ B := by
        have := Finset.disjoint_left.mp (hRd ⟨p, hpk⟩ Bᶜ hBc) hz
        simpa using this
      have : z ∈ (B \ A) ∩ ((univ.biUnion fun p => L p A ∪ R p Aᶜ) ∪
          (univ.biUnion fun p => L p B ∪ R p Bᶜ)) := by
        simp only [mem_inter, mem_sdiff, mem_union, mem_biUnion, mem_univ, true_and]
        exact ⟨⟨hzB, hzA⟩, Or.inr ⟨⟨p, hpk⟩, Or.inr hz⟩⟩
      rw [hne] at this
      simp at this

end Final

end RuzsaUniform.Coloring
