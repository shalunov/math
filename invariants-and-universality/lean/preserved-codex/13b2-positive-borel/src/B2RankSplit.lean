import B2ForcedBits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

def bitFork (M : Presentation O) (p a r s : V.obj) :=
  IU11121.Forcing.Refines O r p ∧ IU11121.Forcing.Refines O s p ∧
    ∃ i u, V.mem i V.omega ∧ Checked V M.carrier i u ∧ Belongs V M.edges r u a ∧
      ∀ t, IU11121.Forcing.Refines O t s → ¬Belongs V M.edges t u a

theorem bitFork.separate {p r s : V.obj} (h : bitFork M p a r s) :
    ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s := by
  obtain ⟨_,_,_,u,_,_,v,n⟩ := h
  rintro ⟨t,l,k⟩
  let z := push u (V.env a)
  have m := (interpret_iff M (.mem 0 1) z l.2.1).mp v
  exact n _ k ((interpret_iff M (.mem 0 1) z l.1).mpr (IU11121.Forcing.monotone _ _ _ m l))

theorem possibleBits.fork {p : V.obj} (q : possibleBits M a p x)
    (g : Generic O S) (l : p ∈ S) (i₀ : V.mem i x)
    (n : ¬g.mem (check M g i) (g.name a)) :
    ∃ r s, s ∈ S ∧ bitFork M p a r s := by
  obtain ⟨j,r,e,u,k,m⟩ := (q _).mp i₀
  rw [check_eq M g k] at n
  let z := push u (V.env a)
  obtain ⟨s,h,v⟩ := (g.truth z (.imp (.mem 0 1) .bot)).mp n
  obtain ⟨t,w,b,c⟩ := g.directed _ l _ h
  refine ⟨r,t,w,e,b,i,u,j,k,m,?_⟩
  intro y f d
  have p₀ := (interpret_iff M (.mem 0 1) z f.1).mp d
  have r₀ := f.trans c
  rw [Forces] at v
  obtain ⟨_,_,v₀⟩ := v _ r₀ p₀
  exact v₀

theorem possibleBits.fixed {p : V.obj} (q : possibleBits M a p x)
    (g : Generic O S) (l : p ∈ S) (h : real (extension M g) (g.name a))
    (n : ¬∃ r s, s ∈ S ∧ bitFork M p a r s) : real V x ∧ check M g x = g.name a := by
  let E := extension M g
  let ι := checkInclusion M g
  have k : E.sub (g.name a) E.omega := (E.laws.power_spec _ _).mp h
  rw [← ι.natural] at k
  refine ⟨(V.laws.power_spec _ _).mpr (fun _ t => ((q _).mp t).1),E.laws.ext _ _ ?_⟩
  intro z
  constructor
  · intro j
    obtain ⟨i,m,rfl⟩ := (ι.members _ _).mp j
    exact Classical.byContradiction fun v => n (q.fork g l m v)
  intro j
  obtain ⟨i,m,rfl⟩ := (ι.members _ _).mp (k _ j)
  obtain ⟨w,h₀,d⟩ := (wantsBit.read M g _ i).mp j
  obtain ⟨t,_,b,c⟩ := g.directed _ l _ h₀
  exact (ι.mem _ _).mpr ((q _).mpr ⟨m,t,b,d.down c⟩)

end IU13B2.Dyadic.InternalTree.Loom
