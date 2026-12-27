import InternalFormula16410
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X : Type u} {C : M.Ctx X} {f g w : X → M.obj}

theorem DP.lift3 (R : M.obj → M.obj → M.obj → Prop)
    (d : ∀ i j k, M.D (fun s => R (s i) (s j) (s k)))
    (a : DF C f) (b : DF C g) (c : DF C w) :
    DP C (fun x => R (f x) (g x) (w x)) := by
  apply a.use (R := fun x y => R y (g x) (w x))
  apply b.up.use (R := fun x z => R x.2 z (w x.1))
  apply c.up.up.use (R := fun x z => R x.1.2 x.2 z)
  refine ⟨[],fun _ j => ?_⟩
  obtain ⟨p,e⟩ := d (j 2) (j 1) (j 0)
  refine ⟨p,fun x v h => (e v).trans ?_⟩
  change R (v (j 2)) (v (j 1)) (v (j 0)) ↔ _
  rw [h.2 0,h.2 1,h.2 2]
  rfl

theorem DP.equi (a : DF C f) (b : DF C g) :
    DP C (fun x => M.Equinum (f x) (g x)) :=
  DP.lift3 (fun x y _ => M.Equinum x y) (fun i j _ => D.equi M i j) a b b

theorem DP.graph (a : DF C f) (b : DF C g) (c : DF C w) :
    DP C (fun x => M.Map (f x) (g x) (w x)) :=
  DP.lift3 M.Map (D.graph M) a b c

theorem DP.product (a : DF C f) (b : DF C g) (c : DF C w) :
    DP C (fun x => M.Product (f x) (g x) (w x)) :=
  DP.lift3 M.Product (by intros; unfold Sets.Product; sets16410) a b c

theorem DF.succ (a : DF C f) : DF C (fun x => M.succ (f x)) :=
  DF.graph (DP.lift3 (M := M) (fun x y _ => x = M.succ y)
    (fun i j _ => D.succEq M i j) (DF.here _) a.up a.up)

theorem DF.image {t A B : M.obj} (a : DF C f) (h : M.Map t A B)
    (m : ∀ x, M.mem (f x) A) : DF C (fun x => M.app t (f x)) :=
  DF.graph ((DP.atPair (DF.const _ t) a.up (DF.here _)).congr fun x =>
    ⟨fun g => (map_at h g).symm,fun e => e.symm ▸ (h.2 _ (m x.1)).2⟩)

abbrev singleC (M : ZFCModel.{u}) : M.Ctx M.obj := fun x => M.env x
theorem DF.input (M : ZFCModel.{u}) : DF (singleC M) (fun x => x) :=
  DF.var _ 0

theorem defineSet (M : ZFCModel.{u}) (A : M.obj) (P : M.obj → Prop) (h : DP (singleC M) P) :
    ∃ B, ∀ x, M.mem x B ↔ M.mem x A ∧ P x := by
  classical
  obtain ⟨l,d⟩ := h
  obtain ⟨p,e⟩ := d (fun c => l.idxOf c + 1) (fun _ => 0)
  let v := fun i : Nat => l[i]?.getD M.empty
  obtain ⟨B,hB⟩ := M.laws.separation p v A
  refine ⟨B,fun x => (hB x).trans (and_congr_right fun _ => e x (push x v)
    ⟨fun c hc => ?_,fun _ => rfl⟩)⟩
  change l[l.idxOf c]?.getD _ = c
  have t := List.idxOf_lt_length_of_mem hc
  rw [List.getElem?_eq_getElem t,List.getElem_idxOf t]
  rfl

theorem defineRel (M : ZFCModel.{u}) (A B : M.obj) (R : M.obj → M.obj → Prop)
    (h : DP (bindC (bindC (singleC M))) (fun x => R x.1.2 x.2)) :
    ∃ r, M.Rel A B r R := by
  obtain ⟨T,t⟩ := M.cartesian A B
  obtain ⟨r,e⟩ := M.defineSet T (fun z => ∃ x y, z = M.ordered x y ∧ R x y)
    (by apply DP.some; apply DP.some; apply DP.both _ h
        exact DP.eq (DF.input M).up.up ((DF.here _).up.ordered (DF.here _)))
  refine ⟨r,fun z hz => (t z).mp ((e z).mp hz).1,?_⟩
  intro x y hx hy
  constructor
  · intro u
    obtain ⟨_,a,b,v,w⟩ := (e _).mp u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
    exact w
  · exact fun u => (e _).mpr ⟨(t _).mpr ⟨x,y,hx,hy,rfl⟩,x,y,rfl,u⟩

macro "df16410" : tactic => `(tactic|
  repeat first | assumption | apply DP.mem | apply DP.eq | apply DP.atPair
               | apply DP.equi | apply DP.graph | apply DP.product
               | apply DP.both | apply DP.either | apply DP.iff | apply DP.neg
               | apply DP.imp | apply DP.some | apply DP.every
               | apply DF.here | apply DF.input | apply DF.const | apply DF.up
               | apply DF.ordered | apply DF.pair | apply DF.succ)

end IU16410.ZFCModel
