import B2ShortTransport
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

/-- Internal list of finite supports in the same ordinal. -/
structure supportList (V : ZFCModel.{0}) (κ L F D : V.obj) : Prop where
  widths : V.Map L V.omega V.omega
  rows : V.Map F V.omega D
  finite : ∀ n, V.mem n V.omega → risingTuple V (V.app L n) κ (V.app F n)

theorem supportList.collect (h : supportList V κ L F D) :
    ∃ X, V.sub X κ ∧ V.AtMost X V.omega ∧
      (∀ n, V.mem n V.omega → risingTuple V (V.app L n) X (V.app F n)) ∧
      ∀ x, V.mem x X ↔ ∃ n, V.mem n V.omega ∧ ∃ i, V.mem i (V.app L n) ∧ V.app (V.app F n) i = x := by
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨R,r⟩ := V.relate κ P (V.env F) (fun s =>
    ∃ n i t, s 1 = V.ordered n i ∧ V.atPair (s 2) n t ∧ V.atPair t i (s 0)) (by sets16410)
  change V.Rel κ P R (fun x y => ∃ n i t, y = V.ordered n i ∧ V.atPair F n t ∧ V.atPair t i x) at r
  obtain ⟨X,a⟩ := V.cut κ (push P (V.env R)) (fun s =>
    ∃ y, V.mem y (s 1) ∧ V.atPair (s 2) (s 0) y) (by sets16410)
  change ∀ x, V.mem x X ↔ V.mem x κ ∧ ∃ y, V.mem y P ∧ V.atPair R x y at a
  have sub : V.sub X κ := fun _ w => ((a _).mp w).1
  have iff (x) : V.mem x X ↔ ∃ n, V.mem n V.omega ∧ ∃ i, V.mem i (V.app L n) ∧ V.app (V.app F n) i = x := by
    constructor
    · intro w
      obtain ⟨k,y,py,b⟩ := (a _).mp w
      obtain ⟨n,i,t,_,d,e⟩ := (r.2 _ _ k py).mp b
      have m := (pair_domain h.rows d).1
      rw [← map_at h.rows d] at e
      exact ⟨n,m,i,(pair_domain (h.finite _ m).1 e).1,map_at (h.finite _ m).1 e⟩
    rintro ⟨n,w,i,v,rfl⟩
    have u := (h.finite _ w).1.2 _ v
    have y := (product_entry p n i).mpr ⟨w,V.omega_ord.1 _ (h.widths.2 _ w).1 _ v⟩
    exact (a _).mpr ⟨u.1,_,y,(r.2 _ _ u.1 y).mpr ⟨n,i,_,rfl,(h.rows.2 _ w).2,u.2⟩⟩
  refine ⟨X,sub,ZFCModel.trans ?_ (omega_square V p),?_,iff⟩
  · obtain ⟨_,l⟩ := V.relate X P (V.env R) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
    apply disjoint_codes l (fun x k => ((a x).mp k).2)
    intro x z y b c d e g
    obtain ⟨n,i,t,eq,b₀,b₁⟩ := (r.2 _ _ (sub _ b) d).mp e
    obtain ⟨m,j,t',eq',c₀,c₁⟩ := (r.2 _ _ (sub _ c) d).mp g
    obtain ⟨rfl,rfl⟩ := ordered_inj (eq.symm.trans eq')
    have w := (pair_domain h.rows b₀).1
    rw [←map_at h.rows b₀] at b₁
    rw [←map_at h.rows c₀] at c₁
    exact (map_at (h.finite _ w).1 b₁).symm.trans (map_at (h.finite _ w).1 c₁)
  intro n w
  have q := h.finite _ w
  exact ⟨⟨q.1.1,fun i v => ⟨(iff _).mpr ⟨n,w,i,v,rfl⟩,(q.1.2 _ v).2⟩⟩,q.2⟩

end IU13B2.Dyadic.InternalTree.Loom
