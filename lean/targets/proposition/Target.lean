import Mathlib

def wishpool_target_prop : Prop :=
  let tree : SimpleGraph (Bool ⊕ (Fin 19 ⊕ Fin 19)) :=
    { Adj := fun u v =>
        match u, v with
        | .inl b, .inl d => b ≠ d
        | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
        | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
        | .inr _, .inr _ => False
      symm := ⟨by
        intro u v
        rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
        all_goals first | exact Ne.symm | exact id⟩
      loopless := ⟨by rintro (b | (i | i)) <;> simp⟩ }
  ∀ coloring : SimpleGraph.TopEdgeLabeling (Fin 40) (Fin 3),
    ∃ (omitted : Fin 3) (copy : (Bool ⊕ (Fin 19 ⊕ Fin 19)) ≃ Fin 40),
      tree.map copy.toEmbedding ≤ (coloring.labelGraph omitted)ᶜ
