import NativeTwin1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {j x : V.obj}

def Flip (D : Orders v) (p z i x : V.obj) :=
  ∀ r, Refines D.plain r z → ∃ y, Refines D.plain y p ∧
    Misses D.plain (fun t => Has V t i x) y ∧
    ∀ s, Refines D.plain r s → ¬V.mem i (dom V s) → Refines D.plain y s

theorem erase (h : Refines D.plain r p) (a : Has V r i x) (b : Has V r j x)
    (ne : i ≠ j) (old : ¬ Has V p i x) :
    ∃ y, Refines D.plain y p ∧ Misses D.plain (fun t => Has V t i x) y ∧
    ∀ s, Refines D.plain r s → ¬V.mem i (dom V s) → Refines D.plain y s := by
  obtain ⟨S,s⟩ := V.defineSet (pts V r) (fun u => u ≠ V.ordered i x) (by slots1634)
  have e := pieces h.1
  have d := row_data (omegaInf V) V.laws.omegaOne_spec e.inner
  have sub : V.sub S (pts V r) := fun _ f => ((s _).mp f).1
  have k : Data V v.c V.omegaTwo V.omega (dom V r) S :=
    ⟨d.sub,d.dom,fun _ f => d.edge _ (sub _ f),IU16410.ZFCModel.trans (sub_bound sub) d.size⟩
  let y := mk V (lead V r) (upper V r) (V.ordered (dom V r) S)
  have keep : ∀ t, Refines D.plain r t → ¬Has V t i x → Refines D.plain y t := by
    intro t l u
    obtain ⟨f,g,m⟩ := pieces_le l
    have w := row_le m
    have c : V.sub (pts V t) S := by
      intro v hv
      exact (s _).mpr ⟨w.2.1 _ hv,fun eq => u (by subst v; exact hv)⟩
    refine build_le l.2.1 f g ⟨valid_row (omegaInf V) V.laws.omegaOne_spec k,m.2.1,
      _,_,_,_,rfl,row_eq m.2.1,w.1,c,?_⟩ (by rw [π₁_pair]; exact fun _ z => e.incl _ (sub _ z))
    intro i j hi hj n x hx
    exact ⟨fun z => (w.2.2 _ _ hi hj n _ hx).mp ⟨sub _ z.1,sub _ z.2⟩,fun z => ⟨c _ z.1,c _ z.2⟩⟩
  refine ⟨y,keep _ h old,?_,fun _ l u => keep _ l fun g => u (g.occupied l.2.1)⟩
  intro t l hit
  have w := row_le (pieces_le l).2.2
  change preserve V V.omegaTwo (dom V t) (pts V t) (dom V y) (pts V y) at w
  simp only [y,dom,pts,lower,mk,res,π₀_pair,π₁_pair] at w
  have bb : V.atPair S j x := (s _).mpr ⟨b,fun eq => ne (ordered_inj (M:=V) eq).1.symm⟩
  have bad := (w.2.2 _ _ (a.occupied h.1) (b.occupied h.1) ne _ (d.keys a).2).mp ⟨hit,w.2.1 _ bb⟩
  exact ((s _).mp bad.1).2 rfl

theorem reversible (hp : D.plain.valid p) (hi : V.mem i v.c) (cov : FullRow V p i) :
    ∃ x, V.mem x V.omegaOne ∧ ∃ z, Refines D.plain z p ∧ Has V z i x ∧ Flip D p z i x := by
  obtain ⟨S,s,c⟩ := points hp
  obtain ⟨x,hx,u⟩ := gap V.laws.omegaOne_spec s
  have no : ¬Used V p x := fun w => u ((c _).mpr w)
  obtain ⟨j,hj,f,n⟩ := fresh_both hp
  have w := row_data (inf_one V) V.laws.omegaTwo_spec (pieces hp).outer
  have ne : i ≠ j := fun eq => f (eq ▸ (w.keys (cov _ hx)).1)
  have h := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hx
  obtain ⟨q,l,d,r,a⟩ := insert_outer hp hj f
    (Z:=V.singleton x) (fun _ e => (V.singleton_iff_mem _ _).mp e ▸ h)
    (finite_low (V.finite_single _) (inf_one V))
  obtain ⟨z,b,k,y⟩ := twin_add l.1 hi hj h (cov.down l _ hx) (a _ ((V.singleton_iff_mem _ _).mpr rfl))
    (by unfold Used; rw [r]; exact no) (by rwa [d])
  refine ⟨x,hx,z,b.trans l,k,?_⟩
  intro t e
  exact erase (e.trans (b.trans l)) (k.down e) (y.down e) ne fun z => no ⟨i,z⟩
end Lock
end
end IU1634.Native
