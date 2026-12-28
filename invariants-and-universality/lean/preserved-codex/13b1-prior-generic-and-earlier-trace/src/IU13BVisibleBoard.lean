import IU13BVisibleProgram

namespace IU13B1.VisibleOrder
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

open IU13B.ModelBT.Wadge.Projective.Candidate
variable {c m q' s' t' n' x' a' b' : M.obj}

def Panel (M : ZFCModel.{0}) (z a : M.obj) :=
  ∃ i b c d j k l, j = M.ordered a b ∧ k = M.ordered c d ∧ l = M.ordered j k ∧ z = M.ordered i l

theorem Panel.eq (l : Panel M z a) (r : Panel M z b) : a = b := by
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,k⟩ := l
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,q⟩ := r
  exact (ordered_inj (M := M) (ordered_inj (M := M)
    (ordered_inj (M := M) (k.symm.trans q)).2).1).1

theorem panel (view : View M i n x e u v z) :
    ∃ a, Panel M z a ∧ ∀ j, M.mem j n → (M.mem j x ↔ M.mem j a) := by
  obtain ⟨a,b,c,d,j,k,l,h,_,_,_,w₀,w₁,w₂,w₃⟩ := view
  exact ⟨a,⟨i,b,c,d,j,k,l,w₀,w₁,w₂,w₃⟩,
    fun y t => ⟨fun r => (h _).mpr ⟨t,r⟩,fun r => ((h y).mp r).2⟩⟩

theorem board {later : Prop} (t : token M M.omega T later)
    (mg : M.Map g (M.power M.omega) (M.power M.omega)) :
    ∃ f, M.Map f T (M.power M.omega) ∧
      ∀ z, M.mem z T → ∀ a, Panel M z a → real M a ∧ M.app f z = M.app g a := by
  obtain ⟨f,r⟩ := M.relate T (M.power M.omega) (M.env g)
    (fun s => ∃ a, Panel M (s 0) a ∧ M.atPair (s 2) a (s 1)) (by unfold Panel; int16410)
  change M.Rel T _ f (fun z y => ∃ a, Panel M z a ∧ M.atPair g a y) at r
  obtain ⟨m,p⟩ := r.map (by
    intro z h
    obtain ⟨i,n,a,b,c,d,hi,q,s,_,_,_,j,k,l,o⟩ := shape_iff.mp t z h
    have hn : M.mem n M.omega := q.elim (fun l => l.2.symm ▸ M.laws.infinity.1.2 _ hi)
      (fun l => l.2.symm ▸ hi)
    have ha : real M a := (M.laws.power_spec _ _).mpr fun _ h' => M.omega_ord.1 _ hn _ (s _ h')
    have l₀ : Panel M z a := ⟨i,b,c,d,j,k,l,o⟩
    refine ⟨_,(mg.2 _ ha).1,⟨a,l₀,(mg.2 _ ha).2⟩,?_⟩
    rintro y _ ⟨a',l',k'⟩
    obtain rfl := l₀.eq l'
    exact (map_at mg k').symm)
  refine ⟨_,m,?_⟩
  intro z h a k
  obtain ⟨b,l,u⟩ := p _ h
  obtain rfl := k.eq l
  exact ⟨(pair_domain mg u).1,(map_at mg u).symm⟩

end IU13B1.VisibleOrder
