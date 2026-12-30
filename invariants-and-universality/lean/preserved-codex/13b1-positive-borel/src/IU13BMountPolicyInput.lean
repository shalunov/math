import IU13BMountPolicyRetained
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable (q : Ground M δ W Clock)

variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ex : Expansion ι q enumE moveE indexE leadE) (t₀ : Track ι q moveE histE playE)
include ex t₀

theorem Ground.raw_prefix (nw : M.mem n M.omega)
    (hn : M.mem h q.positions) (eh : ι.j h = 𝓔.app histE (ι.j n))
    (ln : M.app q.book.Length h = n) :
    M.Map (M.app q.book.Inputs h) n M.two ∧ 𝓔.sub (ι.j (M.app q.book.Inputs h)) playE := by
  have m := (q.scheme.mount.reads _ (q.stable.inside _ hn)).2.2.2.1
  rw [q.binary,ln] at m
  refine ⟨m,?_⟩
  intro z v
  obtain ⟨a,am,rfl⟩ := (ι.members _ _).mp v
  obtain ⟨j,jn,rfl⟩ := m.1 _ am
  have jw := M.omega_ord.1 _ nw _ jn
  obtain ⟨_,x,_,eq,_,read⟩ := q.retained ex t₀ jw
  have d := (read _ _ nw jn hn eh ln).2.2.2.1
  rw [d,ι.ordered,eq]
  exact (t₀.2.1.2 _ (Current.nat_up ι jw)).2

omit ex t₀ in
def Previous (ι : Inclusion M 𝓔) (q : Ground M δ W Clock) (histE moveE : 𝓔.obj)
    (j k t u w : M.obj) :=
  M.mem j M.omega ∧ M.mem k M.omega ∧ M.Map t k M.omega ∧
    (∃ l, ι.j (IITriple M l t u) = 𝓔.app moveE (𝓔.app histE (ι.j j))) ∧
    ∀ n h, M.mem n M.omega → M.mem j n → M.mem h q.positions →
      ι.j h = 𝓔.app histE (ι.j n) → M.app q.book.Length h = n →
      M.app (M.app q.book.Lens h) j = k ∧ M.app (M.app q.book.Words h) j = t ∧
      M.app (M.app q.book.Subtypes h) j = w ∧ (n = M.succ j → M.app q.book.Prev h = u)

end Policies
end Arena
end IU13B1.Neeman
