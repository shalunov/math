import IU841Rectangles
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU842 (agrees cyl)
variable {l r' w D : M}


structure SquareChart (h : d.Inputs K) (P f g p t l r : M) : Prop where
  chart : Chart d P f g
  pair : Paired h.zf P p t
  coords : Coordinates d P l r
  left : ∀ w x a, ap l w x → ap f x a → ap p w a
  right : ∀ w x a, ap r w x → ap f x a → ap t w a

theorem projectGraph (z : d.ZF) (c : Chart d P f g) (fp : fn (el P) (el P) p) :
    ∃ l, fn (el P) (el d.C) l ∧ ∀ w x a, ap l w x → ap f x a → ap p w a := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨l,fl,el'⟩ := (zf842 z).assign P
    (fun w x => ∃ a, IU842.G p w a ∧ IU842.G g a x) (by fm) (el d.C) (by
      intro w wp
      obtain ⟨a,⟨aP,wa⟩,_⟩ := fp.2 _ wp
      obtain ⟨x,⟨_,ax⟩,_⟩ := c.toGraph.2 _ aP
      refine ⟨x,⟨a,wa,ax⟩,?_⟩
      rintro y ⟨b,wb,by'⟩
      obtain rfl := apUnique fp wb wa
      exact apUnique c.toGraph by' ax)
    (fun _ _ _ ⟨_,_,ax⟩ => (apTyped c.toGraph.1 ax).2)
  refine ⟨l,fn842.mp fl,?_⟩
  intro w x a wx xa
  obtain ⟨_,b,wb,bx⟩ := (el' _ _).mp wx
  obtain rfl := apUnique c.toSubset xa ((c.forward _ _).mpr ((c.reverse _ _).mp bx))
  exact wb

theorem squareChart (h : d.Inputs K) : ∃ P f g p t l r, SquareChart h P f g p t l r := by
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨s,v,eo⟩ := split h
  obtain ⟨p,t,a,_,_⟩ := paired h c eo
  obtain ⟨l,fl,ll⟩ := projectGraph h.zf c a.left
  obtain ⟨r,fr,rr⟩ := projectGraph h.zf c a.right
  refine ⟨P,f,g,p,t,l,r,c,a,⟨fl,fr,?_⟩,ll,rr⟩
  intro w u x y wx wy ux uy
  obtain ⟨b,⟨_,xb⟩,_⟩ := c.toSubset.2 _ (apTyped fl.1 wx).2
  obtain ⟨e,⟨_,ye⟩,_⟩ := c.toSubset.2 _ (apTyped fr.1 wy).2
  apply subsetExt h.zf c.space (apTyped fl.1 wx).1 (apTyped fl.1 ux).1
  intro i
  exact pairedAgree (i := i.next) a (ll _ _ _ wx xb) (rr _ _ _ wy ye)
    (ll _ _ _ ux xb) (rr _ _ _ uy ye) (fun _ _ => Iff.rfl) _ (NN.nextGt i)

theorem SquareChart.glue (c : SquareChart h P f g p t l r') (xc : E x d.C) (yc : E y d.C) :
    ∃ w, E w P ∧ ap l w x ∧ ap r' w y := by
  obtain ⟨a,⟨aP,xa⟩,_⟩ := c.chart.toSubset.2 _ xc
  obtain ⟨b,⟨bP,yb⟩,_⟩ := c.chart.toSubset.2 _ yc
  obtain ⟨w,wp,wa,wb⟩ := c.pair.glue aP bP
  obtain ⟨u,⟨uc,wu⟩,_⟩ := c.coords.fst.2 _ wp
  obtain ⟨v,⟨vc,wv⟩,_⟩ := c.coords.snd.2 _ wp
  obtain ⟨e,⟨_,ue⟩,_⟩ := c.chart.toSubset.2 _ uc
  obtain ⟨k,⟨_,vk⟩,_⟩ := c.chart.toSubset.2 _ vc
  obtain rfl := apUnique c.pair.left (c.left _ _ _ wu ue) wa
  obtain rfl := apUnique c.pair.right (c.right _ _ _ wv vk) wb
  have inv (i j : M) (ij : ap f i j) : ap g j i :=
    (c.chart.reverse _ _).mpr ((c.chart.forward _ _).mp ij)
  obtain rfl := apUnique c.chart.toGraph (inv _ _ ue) (inv _ _ xa)
  obtain rfl := apUnique c.chart.toGraph (inv _ _ vk) (inv _ _ yb)
  exact ⟨w,wp,wu,wv⟩
end
end IU841.Link
