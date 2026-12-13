import RuzsaUniformColoringSelection

/- Verified against 1337isnot1337/solved-conjectures, commit 3610dad48596136a808425544d0a2054d0e772ba.
   The imported RuzsaUniform.Coloring.exists_rule supplies two local lists.
   No comparability of the sign sets is required. -/
namespace PhaseSelection
open Finset RuzsaUniform.Coloring

/-- One prescribed threshold. Each side sees only its own mask. -/
theorem atCut {m l t D a : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (hd : 1 ≤ D)
    (ha : a + D ≤ m)
    (hkey : ((2 : ℝ) ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t ≤
      Real.exp (-(2 * m : ℝ))) :
    ∃ P Q : Finset (Fin m) → Finset (Fin m),
      (∀ A, #(P A) ≤ l) ∧ (∀ B, #(Q B) ≤ l) ∧
      ∀ A B, #A ≤ a → a + D ≤ #B →
        ∃ i, i ∈ B ∧ i ∉ A ∧ (i ∈ P A ∨ i ∈ Q B) := by
  classical
  obtain ⟨L,R,hl,hr,dl,dr,hit⟩ := exists_rule (x₀ := a) (y₀ := m-(a+D))
    hm ht hd (by omega) hkey
  refine ⟨L, fun B => R Bᶜ, hl, fun B => hr _, ?_⟩
  intro A B hA hB
  have hc : #Bᶜ ≤ m - (a+D) := by rw [card_compl, Fintype.card_fin]; omega
  by_contra no
  apply hit A Bᶜ hA hc
  constructor
  · intro i hi
    exact mem_compl.mpr fun hib => no ⟨i, hib, disjoint_left.mp (dl A hA) hi, Or.inl hi⟩
  · intro i hi
    have hib : i ∈ B := by
      by_contra h
      exact disjoint_left.mp (dr Bᶜ hc) hi (mem_compl.mpr h)
    by_contra hia
    exact no ⟨i, hib, hia, Or.inr hi⟩

/-- A signed cardinality gap suffices, including pairs of incomparable masks. -/
theorem directed (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : Finset (Fin (k^30)) → Finset (Fin (k^30)),
      (∀ A, #(T A) ≤ 10 * k^25) ∧
      ∀ A B, #A + 2*k^25 ≤ #B →
        ∃ i, i ∈ B ∧ i ∉ A ∧ (i ∈ T A ∨ i ∈ T B) := by
  classical
  let D := k^25
  have hp : 0 < D := Nat.one_le_pow _ _ (by omega)
  have eq : k^30 = k^5 * D := by unfold D; ring
  have hm : 3 ≤ k^30 := by
    have : 2^30 ≤ k^30 := Nat.pow_le_pow_left hk _
    omega
  have rules (j : Fin (k^5)) := atCut (a := j.val * D) (D := D) hm
    (Nat.one_le_pow 15 k (by omega)) hp (by
      calc
        j.val * D + D = (j.val + 1) * D := by ring
        _ ≤ k^5 * D := Nat.mul_le_mul_right _ j.isLt
        _ = k^30 := eq.symm) (key_k hk)
  choose P Q hP hQ hit using rules
  refine ⟨fun A => univ.biUnion fun j => P j A ∪ Q j A, fun A => ?_, ?_⟩
  · calc
      _ ≤ ∑ j : Fin (k^5), #(P j A ∪ Q j A) := card_biUnion_le
      _ ≤ ∑ _j : Fin (k^5), (5*k^20 + 5*k^20) := by
        exact sum_le_sum fun j _ => (card_union_le _ _).trans
          (Nat.add_le_add (hP j A) (hQ j A))
      _ = 10 * k^25 := by simp; ring
  · intro A B gap
    change #A + 2*D ≤ #B at gap
    have hb : #B ≤ k^30 := by simpa using card_le_univ B
    let j := (#A + D - 1) / D
    have div : j * D + (#A + D - 1) % D = #A + D - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have modlt := Nat.mod_lt (#A + D - 1) hp
    have hj : j < k^5 := by
      by_contra! hj
      have := Nat.mul_le_mul_right D hj
      omega
    obtain ⟨i,hb',ha',hi⟩ := hit ⟨j,hj⟩ A B (by change #A ≤ j*D; omega)
      (by change j * D + D ≤ #B; omega)
    refine ⟨i,hb',ha',?_⟩
    rcases hi with hi | hi
    · exact Or.inl (mem_biUnion.mpr ⟨_,mem_univ _,mem_union.mpr (Or.inl hi)⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨_,mem_univ _,mem_union.mpr (Or.inr hi)⟩)

#print axioms PhaseSelection.atCut
#print axioms PhaseSelection.directed
end PhaseSelection
