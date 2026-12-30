import B2CombinedTrack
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

theorem combinedTrack.closedPair (h : combinedTrack V π t₀ A D Y R Q)
    (b : Baire V Y) (d : letterBank V V.omega V.omega A D)
    (r : closed V Y R) : closed V Y Q := by
  intro z u zn un no
  have p := (b _).mp un
  obtain ⟨x,f,xs,fm,l⟩ := d.decode p
  have xn : real V x := (V.laws.power_spec _ _).mpr xs
  by_cases a : avoidRow V π t₀ z x
  · have j := (b _).mpr fm
    have bad : ¬V.atPair R x f :=
      fun v => no ((h z u zn un).mpr ⟨x,f,xn,j,l,a,v⟩)
    obtain ⟨n,i,k,v,w⟩ := r x f xn j bad
    obtain ⟨m,s,e,c⟩ := raw_bound k v
    refine ⟨V.empty,m,V.laws.infinity.1.1,s,?_⟩
    intro z' u' zr ur _ q t
    obtain ⟨y,g,yn,gn,o,_,t'⟩ := (h _ _ zr ur).mp t
    have reads (i) (a : V.mem i m) := l.stable d o p fm ((b _).mp ur) ((b _).mp gn)
      (V.omega_ord.1 _ s _ a) (V.omega_ord.1 _ s _ a) (q _ a)
    exact w _ _ yn gn (fun _ m => (reads _ (e _ m)).1)
      (fun _ m => (reads _ (c _ m)).2) t'
  have fail : ∃ k, V.mem k V.omega ∧ ¬inRawTrack V π t₀ k ∧ ¬(V.mem k z ↔ V.mem k x) := by
    by_contra j
    apply a
    intro k e
    by_cases n : V.mem k V.omega
    · exact Classical.byContradiction fun l => j ⟨_,n,e,l⟩
    exact ⟨fun q => (n ((V.laws.power_spec _ _).mp zn _ q)).elim,fun q => (n (xs _ q)).elim⟩
  obtain ⟨k,m,c,e⟩ := fail
  have s := V.laws.infinity.1.2 _ m
  have i : V.mem k (V.succ k) := (V.mem_succ _ _).mpr (.inr rfl)
  refine ⟨_,_,s,s,?_⟩
  intro z' u' zr ur v q t
  obtain ⟨y,g,_,gn,o,p',_⟩ := (h _ _ zr ur).mp t
  have read := l.stable d o p fm ((b _).mp ur) ((b _).mp gn) m m (q _ i)
  exact e ((v _ i).trans ((p' _ c).trans read.1.symm))

def signedBody (V : ZFCModel.{0}) (π Y Q : V.obj) (P : V.obj → V.obj → Prop) :=
  Baire V Y ∧ closed V Y Q ∧ ∀ x y, real V x → real V y →
    (P x y ↔ ∃ a, real V a ∧ rawInputs V π x y a ∧ ¬∃ u, V.mem u Y ∧ V.atPair Q a u)

theorem fourMatrix.closedBody {p : V.obj → V.obj → Prop} (s : fourMatrix V p) (d : Grid V π) :
    ∃ Y Q, signedBody V π Y Q p := by
  obtain ⟨S,c,t⟩ := s.screen d
  obtain ⟨Y,R,b,k,_,r⟩ := ClosedCertificate.internal_borel_closed_both c false
  obtain ⟨A,D,j⟩ := letterBank.ordinary V
  obtain ⟨Q,h⟩ := buildTrack V π (V.succ V.two) A D Y R
  refine ⟨Y,Q,b,h.closedPair b j k,?_⟩
  intro x y i l
  rw [t _ _ i l]
  refine exists_congr fun a => and_congr_right fun v => and_congr_right fun _ => ?_
  rw [h.projection b j v]
  constructor
  · rintro z ⟨w,f,u,m,e,g⟩
    exact ((r w u).mp ⟨f,m,g⟩ : ¬V.mem w S) (z _ u e)
  intro q w u e
  by_contra y
  obtain ⟨_,m,g⟩ := (r w u).mpr y
  exact q ⟨w,_,u,m,e,g⟩

end IU13B2.Dyadic.InternalTree.Loom
