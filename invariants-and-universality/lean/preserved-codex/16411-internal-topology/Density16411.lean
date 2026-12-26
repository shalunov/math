import Metric16411

/-! Internal dense centers from a small basis give at most K opens
in the quotient basis. The argument requires no continuum hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {s u X m e n q t : M.obj}

theorem centers (h : GroupTopology G s) (w : WeightLE G s M.K) :
    ∃ A F, M.AtMost A M.K ∧ M.Map F A G.carrier ∧
      ∀ U, M.mem U s → ∀ x, M.mem x U → ∃ j, M.mem j A ∧ M.mem (M.app F j) U := by
  obtain ⟨B,l,p,k⟩ := basic_section h w
  obtain ⟨A,a⟩ := M.cut B (M.env B) (fun s => ∃ y, M.mem y (s 0)) (by sets16410)
  have sub : M.sub A B := fun _ e => ((a _).mp e).1
  obtain ⟨r,v⟩ := M.relate A G.carrier (M.env G.id) (fun s => M.mem (s 1) (s 0)) (by sets16410)
  change M.Rel A G.carrier r (fun V y => M.mem y V) at v
  obtain ⟨F,f,e⟩ := ZFCModel.select v fun V hv => by
    obtain ⟨b,x,hx⟩ := (a _).mp hv
    exact ⟨x,h.subsets _ (p _ b) _ hx,hx⟩
  refine ⟨A,F,ZFCModel.trans (sub_bound sub) l,f,?_⟩
  intro U v x hx
  obtain ⟨V,b,d,j⟩ := k U v x (h.subsets _ v _ hx) hx
  have g := (a _).mpr ⟨b,x,d⟩
  exact ⟨V,g,j _ (e _ g)⟩

def Label (M : ZFCModel.{u}) (A m n u q F W p : M.obj) :=
  ∃ j i x V, p = M.ordered j i ∧ M.atPair F j x ∧ M.atPair u i V ∧
    Window M A m n u q x V W

theorem Uniform.weight (a : Uniform G s u X m e n q t) (w : WeightLE G s M.K) :
    WeightLE a.raw.group t M.K := by
  have h := a.scale
  obtain ⟨A,F,l,f,dense⟩ := centers h.top.toGroupTopology w
  obtain ⟨J,j⟩ := M.cartesian A M.omega
  obtain ⟨D,d⟩ := M.cartesian M.K M.K
  have low : M.AtMost J M.K := ZFCModel.trans
    (product_bound j d l (sub_bound (M.laws.K_spec.1.1.1.1 _ (omega_lt_K M))))
      (square M.laws.K_spec.1 d)
  obtain ⟨R,r⟩ := M.relate t J (push G.carrier (push G.mul (push G.inv
    (push u (push q (M.env F))))))
    (fun z => Label M (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 0) (z 1))
    (by unfold Label Window BallP Close Half Mult; sets16410)
  change M.Rel t J R (Label M G.carrier G.mul G.inv u q F) at r
  obtain ⟨B,b⟩ := M.cut t (M.env R) (fun s => ∃ p, M.atPair (s 1) (s 0) p) (by sets16410)
  change ∀ W, M.mem W B ↔ M.mem W t ∧ ∃ p, M.atPair R W p at b
  have sub : M.sub B t := fun _ k => ((b _).mp k).1
  obtain ⟨L,l'⟩ := M.relate B J (M.env R) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel B J L (M.atPair R) at l'
  have bd : M.AtMost B J := by
    apply disjoint_codes l'
    · intro W k
      obtain ⟨p,hp⟩ := ((b _).mp k).2
      exact ⟨p,(rdom r hp).2,hp⟩
    · intro W Z p _ _ _ k v
      obtain ⟨a,i,x,V,rfl,g,o,c⟩ := rat r k
      obtain ⟨a',i',x',V',e,g',o',c'⟩ := rat r v
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      rw [← map_at f g',map_at f g,← map_at h.graph o',map_at h.graph o] at c'
      exact M.laws.ext _ _ fun y => (c y).trans (c' y).symm
  obtain ⟨N,nb⟩ := indexed (ZFCModel.trans bd low)
    (X := X) (fun _ k => ((a.opens _).mp (sub _ k)).1) sub
  refine ⟨N,?_⟩
  intro U v y hy e
  obtain ⟨x,rfl⟩ := a.raw.lift hy
  obtain ⟨i,hi,k⟩ := ((a.opens _).mp v).2 x e
  have h1 := nextN hi
  have h2 := nextN h1
  obtain ⟨V,hV,xv,c⟩ := h.neighborhood h2 x
  obtain ⟨l,hl,p⟩ := dense V hV x.val xv
  let z : Pt G := ⟨M.app F l,(f.2 _ hl).1⟩
  have close := c z p
  obtain ⟨W,g,o,_,inside⟩ := a.win (x := z) h1
  have hw : M.mem W B := (b _).mpr ⟨o,_,(r.2 _ _ o ((j _).mpr ⟨l,_,hl,h1,rfl⟩)).mpr
    ⟨_,_,_,_,rfl,(f.2 _ hl).2,(h.graph.2 _ h1).2,g⟩⟩
  have hit : M.mem (valQ q x) W := (g _).mpr ((a.raw.ball (x := z) (y := x) h).mpr
    ⟨_,h2,fun _ t => h.tri h1 close.symm t⟩)
  obtain ⟨p,Z,hp,bz,xz,wz,sec⟩ := nb W hw _ hit
  refine ⟨p,Z,hp,bz,xz,?_,sec⟩
  intro y zy
  obtain ⟨a',rfl⟩ := a.raw.lift (((a.opens _).mp bz).1 _ zy)
  exact k _ (h.tri hi (close.mono (h.desc h1)) (inside a' (wz _ zy)))

theorem Uniform.refine (a : Uniform G s u X m e n q t) :
    ∃ V, M.mem V t ∧ M.mem e V ∧ ∀ y, M.mem y G.carrier →
      M.mem (M.app q y) V → M.mem y (M.app u M.empty) := by
  obtain ⟨V,_,v,p,k⟩ := a.win (x := 1) (zero M)
  refine ⟨V,v,a.raw.unit ▸ (show M.mem (M.app q G.id) V from p),?_⟩
  intro y hy h
  let b : Pt G := ⟨y,hy⟩
  have z := (k b h).1
  rw [inv_one,one_mul] at z
  exact z

end IU16411.Top
