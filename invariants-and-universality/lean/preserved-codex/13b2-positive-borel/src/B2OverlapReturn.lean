import B2OverlapOld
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

theorem overlapStep.reflects (ι : Inclusion V N₀)
    (h : overlapStep N₀ N₀.omega (ι.j γ) (ι.j p₁) (ι.j p₂)) :
    overlapStep V V.omega γ p₁ p₂ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,w,l,b,c,r,s,d,j,u,v⟩ := h
  obtain ⟨n,a,b',f,g,h,rfl,rfl,rfl,rfl,rfl⟩ := pairedLevel.old ι p
  obtain ⟨m,x,y,F,G,t,rfl,rfl,rfl,rfl,rfl⟩ := pairedLevel.old ι q
  have sub {i k} (e : N₀.sub (ι.j i) (ι.j k)) : V.sub i k :=
    fun _ h => (ι.mem _ _).mp (e _ ((ι.mem _ _).mpr h))
  have bits {i k} (e : takeBits N₀ (ι.j i) (ι.j n) (ι.j k)) : takeBits V i n k :=
    fun z => by simpa only [ι.mem] using e (ι.j z)
  rw [←ι.natural] at w
  refine ⟨_,_,_,_,_,_,_,_,_,_,h,t,(ι.mem _ _).mp w,?_,sub b,sub c,
    function_on.mpr (checked_map_return ι (function_on.mp r)),
    function_on.mpr (checked_map_return ι (function_on.mp s)),bits d,bits j,sub u,sub v⟩
  intro i
  have e : ι.j i = ι.j n ↔ i = n := ⟨ι.inj _ _,congrArg ι.j⟩
  simpa only [ι.mem,e] using l (ι.j i)

theorem overlapGraph.reflects (h : overlapGraph V γ T U P J) (ι : Inclusion V N₀)
    (t : N₀.Map s₀ N₀.omega (ι.j P))
    (j : ∀ n, N₀.mem n N₀.omega → overlapStep N₀ N₀.omega (ι.j γ)
      (N₀.app s₀ n) (N₀.app s₀ (N₀.succ n))) :
    ∃ b, Branch V P J b ∧ ι.j (V.app b V.empty) = N₀.app s₀ N₀.empty := by
  obtain ⟨p,c,r⟩ := (ι.members _ _).mp (t.2 _ N₀.laws.infinity.1.1).1
  have d : Branch N₀ (ι.j P) (ι.j J) s₀ := by
    refine ⟨t,?_⟩
    intro n l
    have u := j n l
    obtain ⟨x,m,e⟩ := (ι.members _ _).mp (t.2 _ l).1
    obtain ⟨y,v,a⟩ := (ι.members _ _).mp (t.2 _ (N₀.laws.infinity.1.2 _ l)).1
    rw [←e,←a] at u ⊢
    exact (ι.graph _ _ _).mpr ((h.steps _ _ m v).mpr (overlapStep.reflects ι u))
  obtain ⟨b,g,z⟩ := rooted_path_down d c r.symm
  exact ⟨b,g,(congrArg ι.j z).trans r⟩

end IU13B2.Dyadic.InternalTree.Loom
