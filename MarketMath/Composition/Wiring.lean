import MarketMath.Foundations.OpenSystem

namespace MarketMath.OpenSystem

universe s₁ s₂ i₁ o₁ i₂ o₂ i o

variable {S₁ : Type s₁} {S₂ : Type s₂} {I₁ : Type i₁} {O₁ : Type o₁}
variable {I₂ : Type i₂} {O₂ : Type o₂} {I : Type i} {O : Type o}

/-- A system step with both local actions present. The wire is an arbitrary relation
on the exterior labels and both interfaces. It supplies the compatibility condition. -/
def wire (left : OpenSystem S₁ I₁ O₁) (right : OpenSystem S₂ I₂ O₂)
    (compatible : I → O → I₁ → O₁ → I₂ → O₂ → Prop) :
    OpenSystem (S₁ × S₂) I O where
  step before input output after :=
    ∃ in₁ out₁ in₂ out₂, compatible input output in₁ out₁ in₂ out₂ ∧
      left.step before.1 in₁ out₁ after.1 ∧ right.step before.2 in₂ out₂ after.2

variable {left : OpenSystem S₁ I₁ O₁} {right : OpenSystem S₂ I₂ O₂}
variable {compatible : I → O → I₁ → O₁ → I₂ → O₂ → Prop}

theorem wire_step_edges {before after : S₁ × S₂} {input : I} {output : O}
    (h : (wire left right compatible).step before input output after) :
    left.edge before.1 after.1 ∧ right.edge before.2 after.2 := by
  obtain ⟨in₁, out₁, in₂, out₂, _, step₁, step₂⟩ := h
  exact ⟨⟨in₁, out₁, step₁⟩, ⟨in₂, out₂, step₂⟩⟩

/-- Lifts two contracts on synchronized actions while retaining their actual local labels. -/
theorem wire_respects
    {L : S₁ → I₁ → O₁ → S₁ → Prop} {R : S₂ → I₂ → O₂ → S₂ → Prop}
    (leftRespects : left.Respects L) (rightRespects : right.Respects R) :
    (wire left right compatible).Respects (fun before input output after =>
      ∃ in₁ out₁ in₂ out₂, compatible input output in₁ out₁ in₂ out₂ ∧
        L before.1 in₁ out₁ after.1 ∧ R before.2 in₂ out₂ after.2) := by
  intro before input output after step
  obtain ⟨in₁, out₁, in₂, out₂, connect, step₁, step₂⟩ := step
  exact ⟨in₁, out₁, in₂, out₂, connect, leftRespects step₁, rightRespects step₂⟩

theorem wire_reaches_projects {before after : S₁ × S₂}
    (h : (wire left right compatible).Reaches before after) :
    left.Reaches before.1 after.1 ∧ right.Reaches before.2 after.2 := by
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ last ih =>
      obtain ⟨_, _, step⟩ := last
      obtain ⟨step₁, step₂⟩ := wire_step_edges step
      exact ⟨ih.1.tail step₁, ih.2.tail step₂⟩

end MarketMath.OpenSystem
