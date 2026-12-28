import IU13BSecondMeeting

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

def Present (e : Inclusion M E) (G : Set M.obj) (Z : E.obj) :=
  ∀ p, E.mem p Z ↔ ∃ q ∈ G, e.j q = p

def Combined (e : Inclusion M E) (G : Set M.obj) (R : E.obj) :=
  ∀ z, E.mem z R ↔ ∃ s H, M.ordered s H ∈ G ∧ E.mem z (e.j s)

theorem combine (g : Generic (second D f m) G) (p : Present e G Z₁) :
    ∃ R, Combined e G R := by
  obtain ⟨R,b⟩ := E.cut (e.j D.tags) (E.env Z₁)
    (fun a => ∃ s H, E.atPair (a 1) s H ∧ E.mem (a 0) s) (by int16410)
  change ∀ x, E.mem x R ↔ E.mem x (e.j D.tags) ∧ ∃ s H, E.atPair Z₁ s H ∧ E.mem x s at b
  refine ⟨R,fun z => (b z).trans ?_⟩
  constructor
  · rintro ⟨_,s,H,t,y⟩
    obtain ⟨q,hq,eq⟩ := (p _).mp t
    obtain ⟨u,J,_,rfl⟩ := split_stock D (g.valid _ hq)
    rw [e.ordered] at eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) eq
    exact ⟨_,_,hq,y⟩
  rintro ⟨s,H,v,t⟩
  have h := (stock_pair D _ _).mp (g.valid _ v)
  exact ⟨(transferSub e _ _).mpr ((D.stemsets _).mp h.1).1 _ t,
    _,_,(p _).mpr ⟨_,v,e.ordered _ _⟩,t⟩

theorem at_row (g : Generic (second D f m) G) (b : Combined e G R)
    {k' u' v' : E.obj} (t : Row E R (e.j i) k' u' v') :
    ∃ s H, M.ordered s H ∈ G ∧ ∃ k u v, M.mem k M.omega ∧ real M u ∧ real M v ∧
      Row M s i k u v ∧ e.j k = k' ∧ e.j u = u' ∧ e.j v = v' := by
  obtain ⟨s,H,l,z⟩ := (b _).mp t
  have h := (stock_pair D _ _).mp (g.valid _ l)
  obtain ⟨a,u,eq⟩ := (e.members _ _).mp z
  obtain ⟨j,k,x,y,_,hk,hx,hy,rfl⟩ := (D.table _).mp (((D.stemsets _).mp h.1).1 _ u)
  rw [transferTag] at eq
  obtain ⟨t',d,f',v⟩ := tag_injective (V := E) eq
  obtain rfl := e.inj _ _ t'
  exact ⟨s,H,l,k,x,y,hk,hx,hy,u,d,f',v⟩

theorem stable (g : Generic (second D f m) G) (a : M.ordered s H ∈ G)
    (hi : M.mem i M.omega) (hk : M.mem k M.omega) (c : Term M M.omega (C M) s i k)
    (b : M.ordered t K ∈ G) (hl : M.mem l M.omega) (hx : real M x) (hy : real M y)
    (v : Row M t i l x y) : Row M s i l x y := by
  obtain ⟨w,_,p,d,o⟩ := jointly g a b
  obtain ⟨_,_,terms,endAt⟩ := p.2.2
  obtain ⟨j,hj,h⟩ := terms i (endAt i hi l hl x hx y hy (o.1 _ v))
  obtain ⟨rfl,sub,_⟩ := h.1 _ hl _ hx _ hy (o.1 _ v)
  obtain ⟨_,hv,q,_⟩ := c.2.1 _ (zero_real M) (fun _ h => (M.laws.empty_spec _ h).elim)
  obtain ⟨rfl,_⟩ := h.1 _ hk _ (zero_real M) _ hv (d.1 _ q)
  obtain ⟨z,hz,rw',_⟩ := c.2.1 _ hx sub
  obtain ⟨_,_,_,uniq⟩ := h.2.1 _ hx sub
  have u := (uniq _ hy (o.1 _ v)).trans (uniq _ hz (d.1 _ rw')).symm
  exact u.symm ▸ rw'

end IU13B.ModelBT.Wadge.Rank.Successor
