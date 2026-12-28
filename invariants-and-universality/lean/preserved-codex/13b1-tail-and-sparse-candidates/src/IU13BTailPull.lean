import IU13BTailIso

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable {W E₀ J₀ : ZFCModel.{0}} {U₁ : E₀.obj}

theorem pull_event (u : Inclusion V W) (v : Inclusion V E₀) (j : Inclusion W E₀)
    (k : ∀ x, j.j (u.j x) = v.j x) (onto : Function.Surjective j.j)
    {T₁ B₁ : E₀.obj}
    (top : ∀ R, E₀.mem R T₁ ↔ CantorOpen E₀ R) (gen : Generated E₀ (C E₀) T₁ B₁)
    (m : E₀.mem U₁ B₁) :
    ∃ t b X, (∀ R, W.mem R t ↔ CantorOpen W R) ∧ Generated W (C W) t b ∧ W.mem X b ∧
      ∀ x, real W x → (E₀.mem (j.j x) U₁ ↔ W.mem x X) := by
  obtain ⟨H,p⟩ := pairing_exists V
  obtain ⟨r,_,z⟩ := SyntaxTree.encode (pairing_image v p) (Candidate.tags E₀)
    ((SyntaxTree.characterization top gen _).mp m)
  obtain ⟨r,rfl⟩ := onto r
  exact RealRun.recover u v j k p z

theorem pull_filter (u : Inclusion V W) (v : Inclusion V E₀) (j : Inclusion W E₀)
    (k : ∀ x, j.j (u.j x) = v.j x) (onto : Function.Surjective j.j)
    (m : Visible v U₁ G) : ∃ U, Visible u U G := by
  obtain ⟨U,rfl⟩ := onto U₁
  refine ⟨U,?_⟩
  intro x
  apply (j.mem _ _).symm.trans
  rw [m]
  exact exists_congr fun t => and_congr_right fun _ => by rw [←k,IU13B1.Transport.equal]

end IU13B1.Tail
