import IU13BViewsMeasures

namespace IU13B1.Views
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


def Pulls (M : ZFCModel.{0}) (z n κ A p R E : M.obj) :=
  ∀ s g, Rising M s n κ → M.Map g A κ → Change M s p g → (M.atPair E z s ↔ M.mem g R)

theorem pushforward (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hn : M.mem n M.omega) (e' : M.Map f A κ)
    (h' : Form M A κ n p f) (c : Pulls M z n κ A p R E) :
    Mass M μ z n E ↔ Big M κ μ A f R := by
  obtain ⟨m',s',y',k'⟩ := h'
  constructor
  · rintro ⟨X,k,h⟩
    refine ⟨X,k,?_⟩
    intro a g v' mg j'
    obtain ⟨s,i',t'⟩ := compose_rising y' v'
    exact (c _ _ (i'.weaken (u₀.sets _ k)) mg (commute v'.1 k' j' t')).mp (h _ i')
  rintro ⟨Y,hY,h⟩
  apply census o u₀ l w hn
  intro X hX
  obtain ⟨Z,u',sub,sub'⟩ := u₀.inter _ _ hX hY
  obtain ⟨a,r'⟩ := long o u₀ u'
  obtain ⟨g,mg,j'⟩ := compose e' (widen r'.1 (u₀.sets _ u'))
  obtain ⟨s,i',t'⟩ := compose_rising y' r'
  exact ⟨s,i'.weaken sub,(c _ _ (i'.weaken (u₀.sets _ u')) mg
    (commute r'.1 k' j' t')).mpr (h _ _ (r'.weaken sub') mg j')⟩

theorem Bundle.event (h' : Bundle M κ μ T P D η)
    (hz : M.mem z T) (hn : M.mem n M.omega) (m' : M.Map p A n) (R : M.obj) :
    ∃ E, M.sub E D ∧ Pulls M z n κ A p R E := by
  obtain ⟨S,t'⟩ := coloring M R κ m'
  obtain ⟨E,c⟩ := M.cut D (push z (M.env S))
    (fun s => ∃ x, s 0 = M.ordered (s 1) x ∧ M.mem x (s 2)) (by int16410)
  refine ⟨E,fun _ h => ((c _).mp h).1,?_⟩
  intro s g v' mg j'
  refine Iff.trans ?_ (t' s v'.1 g mg j')
  rw [show M.atPair E z s ↔ _ from c (M.ordered z s)]
  exact ⟨fun ⟨_,_,e,l⟩ => (ordered_inj (M := M) e).2.symm ▸ l,
    fun h => ⟨h'.inside hz hn v'.1,s,rfl,h⟩⟩

theorem Bundle.image (h' : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hz : M.mem z T) (ln : Length M z n)
    (hn : M.mem n M.omega) (e' : M.Map f A κ) (form : Form M A κ n p f) (R : M.obj) :
    ∃ E, M.sub E D ∧ Pulls M z n κ A p R E ∧ (M.atPair η z E ↔ Big M κ μ A f R) := by
  obtain ⟨E,sub,pull⟩ := h'.event hz hn form.1 R
  exact ⟨E,sub,pull,(h'.row hz ln sub).trans (pushforward o u₀ l w hn e' form pull)⟩

end IU13B1.Views
