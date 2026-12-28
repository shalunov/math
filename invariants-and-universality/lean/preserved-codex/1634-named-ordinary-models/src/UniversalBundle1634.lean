import GuestWords1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y V G C H J F A W D : ZFSet.{u}} {test : ZFSet.{u} → Prop}

theorem equal_pow (h : PowerSize M omega V) (y : Pow M omega Y) (U : Space M) :
    EqualSize M Y V := by
  obtain ⟨T,m,s,e⟩ := h
  have u : Pow M omega T := ⟨m,fun x => ⟨fun t => ⟨U.down m t,(s x (U.down m t)).mp t⟩,
    fun t => (s x t.1).mpr t.2⟩⟩
  exact pow_unique u y ▸ e

include U in
theorem universal_bundle (vm : V ∈ M) (wm : omega ∈ M) (y : Pow M omega Y)
    (size : PowerSize M omega V) (m : W ∈ M) (w : Injects (prod grid omega) omega W)
    (jm : J ∈ M) (p : PackedAll M V J F test) (gm : G ∈ M) (r : ReadsTable Y V F G A test)
    (dm : D ∈ M) (d : BundleLaw Y W A D) : UniversalSquare M Y D := by
  obtain ⟨C,cm,c,_⟩ := equal_pow size y U
  refine ⟨dm,d.1,?_⟩
  intro H hm h
  obtain ⟨T,tm,q⟩ := guest_words U vm wm y.1 cm hm c h
  obtain ⟨L,lm,R,rm,l,f,e⟩ := p.2.2 _ tm
  obtain ⟨K,km,k,read⟩ := left_bundle U y vm wm cm jm lm gm m c.1 p.1.1 l r.1 w
  obtain ⟨X,xm,x,a⟩ := comp_map U y.1 vm vm cm rm c.1 f
  obtain ⟨B,bm,b,s⟩ := comp_map U y.1 vm y.1 xm gm x r.1
  refine ⟨_,km,_,bm,k,b,?_⟩
  intro z t z' t' u v kh bh
  have um := (pair_mem_prod.mp (k.1 kh)).2
  have vv := (pair_mem_prod.mp (b.1 bh)).2
  obtain ⟨i,o,_⟩ := c.1.2 _ t
  obtain ⟨j,o',_⟩ := c.1.2 _ t'
  have iv := (pair_mem_prod.mp (c.1.1 o)).2
  have jv := (pair_mem_prod.mp (c.1.1 o')).2
  apply word_match y h d.1 t t' um vv
  intro α β ha hb n nn
  rw [← q n nn _ _ _ _ _ o o' ha,e n nn i iv j jv,d.2 _ um _ vv _ hb n nn]
  have eval {k₀ t₀ l₀ r₀} (g₀ : pair (pair i (pair n k₀)) t₀ ∈ J)
      (l' : pair t₀ l₀ ∈ L) (r' : pair j r₀ ∈ R) :
      pair (SliceCode W u (pair n k₀)) v ∈ A ↔
        ∃ a ∈ V, pair (pair l₀ r₀) a ∈ F ∧ test a := by
    have lv := (pair_mem_prod.mp (l.1 l')).2
    have rv := (pair_mem_prod.mp (f.1 r')).2
    obtain ⟨y,g,_⟩ := r.1.2 _ lv
    obtain ⟨y',g',_⟩ := r.1.2 _ rv
    have hy := read _ _ kh _ _ _ _ _ o g₀ l' g
    have eq := func_single b bh (s _ _ _ (a _ _ _ o' r') g')
    rw [hy,eq]
    exact r.2 _ lv _ rv _ _ g g'
  constructor
  · rintro ⟨k',s',_,_,l,_,_,_,_,g,z,a⟩
    exact ⟨_,s',(eval l g z).mpr a⟩
  rintro ⟨k',s',l'⟩
  obtain ⟨t₀,g₀,_⟩ := p.1.1.2 _ (pair_mem_prod.mpr ⟨iv,pair_mem_prod.mpr ⟨nn,s'⟩⟩)
  have tv := (pair_mem_prod.mp (p.1.1.1 g₀)).2
  obtain ⟨a,j₀,_⟩ := l.2 _ tv
  obtain ⟨b,h₀,_⟩ := f.2 _ jv
  exact ⟨k',s',_,tv,g₀,_,(pair_mem_prod.mp (l.1 j₀)).2,_,(pair_mem_prod.mp (f.1 h₀)).2,
    j₀,h₀,(eval g₀ j₀ h₀).mp l'⟩

end IU1634.Internal
