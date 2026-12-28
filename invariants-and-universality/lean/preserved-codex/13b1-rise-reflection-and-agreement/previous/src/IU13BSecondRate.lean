import IU13BSecondStream

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

theorem rate (g : Generic (second D f m) G) (b : Combined e G R) (hx : real M x) :
    ∃ j, E.mem j E.omega ∧ FixedFrom E E.omega (C E) R j (e.j x) (e.j (M.app f x)) := by
  obtain ⟨s,H,p,t⟩ := committed g hx
  have ds := (stock_pair D _ _).mp (g.valid _ p)
  obtain ⟨l,hl,_,w⟩ := ds.2.2
  refine ⟨e.j l,by rw [←e.natural,e.mem]; exact hl,?_⟩
  intro i hi v u o
  rw [←e.natural] at hi
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨z,K,q,y,oy,rfl⟩ := read_old g b o
  obtain ⟨_,_,_,a,c⟩ := jointly g p q
  obtain ⟨j,_,e',tests⟩ := a.2.2 x t
  have inactive : ¬Active M M.omega (C M) s n x := by
    rintro ⟨_,_,d,k,hk,d',hd,r,_⟩
    exact v ((e.mem _ _).mpr (w _ hn _ hk _ hd _ d r))
  have l' := tests n hn inactive y oy.1 (Out.mono c.1 oy)
  rw [map_at m e']
  exact (transferWord e _ _ _).mpr (fun _ hi => (l' _ hi).symm)

def Follows (e : Inclusion M E) (G : Set M.obj) (R : E.obj) :=
  ∀ p ∈ G, ∀ x y, M.atPair p x y →
    ∃ j, E.mem j E.omega ∧ FixedFrom E E.omega (C E) R j (e.j x) (e.j y)

noncomputable def through (g : Generic (IU13B2.Dyadic.first M) G) (i : Inclusion (Ext g) E) : Inclusion M E where
  j := fun x => i.j ((emb g).j x)
  inj := fun _ _ e => (emb g).inj _ _ (i.inj _ _ e)
  members := by
    intro a t
    rw [i.members]
    constructor
    · rintro ⟨u,v,rfl⟩
      obtain ⟨x,hx,rfl⟩ := ((emb g).members _ _).mp v
      exact ⟨x,hx,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,((emb g).mem _ _).mpr hx,rfl⟩

theorem follows (g : Generic (IU13B2.Dyadic.first M) G)
    (i : Inclusion (Ext g) E) {Y : Set (Ext g).obj}
    (h : Generic (successor D g) Y) (b : Combined i Y R) : Follows (through g i) G R := by
  intro p hp x y t
  have a : Valid M p := g.valid _ hp
  have u := real_image (emb g) (inputs a t).1
  have j := rate (D := refresh D g) (m := real_assignment g) h b u
  change ∃ l, E.mem l E.omega ∧ FixedFrom E E.omega (C E) R l
    (i.j (ck g x)) (i.j ((Ext g).app (F g) (ck g x))) at j
  rw [f_at g hp t] at j
  exact j

end IU13B.ModelBT.Wadge.Rank.Successor
