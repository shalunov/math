import SharpActualEMBoundedFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
  {L X B Move Fixed Key Words α Stock : V.obj}

/-- The literal comparison set of the actual rows is internally well-founded.
Even when the same value has several names, each nonempty set of rows
contains a minimal row. Never appeal to external well-foundedness of V. -/
theorem sharp_actual_em_comparisons (xm : V.Map X L T) :
    ∃ Q, V.Rel L L Q (fun a b => V.mem (V.app X a) (V.app X b)) ∧
      (∀ D, V.sub D L → (∃ d, V.mem d D) →
        ∃ d, V.mem d D ∧ ∀ e, V.mem e D → ¬ V.atPair Q e d) ∧
      ∀ f, V.Map f V.omega L →
        ¬ ∀ n, V.mem n V.omega → V.atPair Q (V.app f (V.succ n)) (V.app f n) := by
  obtain ⟨Q,r⟩ := V.relate L L (V.env X)
    (fun s => ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 2) (s 1) y ∧ V.mem x y)
    (by int16410)
  change V.Rel L L Q (fun a b => ∃ x y, V.atPair X a x ∧ V.atPair X b y ∧ V.mem x y) at r
  have qr : V.Rel L L Q (fun a b => V.mem (V.app X a) (V.app X b)) := by
    refine ⟨r.1,fun a b al bl => (r.2 _ _ al bl).trans ?_⟩
    exact ⟨fun ⟨_,_,ax,by',xy⟩ => by change V.mem (V.app X a) (V.app X b); rwa [map_at xm ax,map_at xm by'],
      fun h => ⟨_,_,(xm.2 _ al).2,(xm.2 _ bl).2,h⟩⟩
  have least (K : V.obj) (kl : V.sub K L) (ne : ∃ d, V.mem d K) :
      ∃ d, V.mem d K ∧ ∀ e, V.mem e K → ¬ V.atPair Q e d := by
    obtain ⟨A,ar⟩ := V.cut T (push K (V.env X))
      (fun s => ∃ a, V.mem a (s 1) ∧ V.atPair (s 2) a (s 0)) (by int16410)
    change ∀ x, V.mem x A ↔ V.mem x T ∧ ∃ a, V.mem a K ∧ V.atPair X a x at ar
    have member (a : V.obj) (ak : V.mem a K) : V.mem (V.app X a) A :=
      (ar _).mpr ⟨(xm.2 _ (kl _ ak)).1,a,ak,(xm.2 _ (kl _ ak)).2⟩
    obtain ⟨z,zk⟩ := ne
    obtain ⟨x,xa,min⟩ := V.laws.foundation A (nonempty_set (member z zk))
    obtain ⟨_,d,dk,dx⟩ := (ar _).mp xa
    refine ⟨d,dk,fun e ek eq => min _ ?_ (member e ek)⟩
    rw [← map_at xm dx]
    exact (qr.2 _ _ (kl _ ek) (kl _ dk)).mp eq
  refine ⟨Q,qr,least,?_⟩
  intro f fm descent
  obtain ⟨K,kr⟩ := V.cut L (V.env f) (fun s => ∃ n, V.atPair (s 1) n (s 0)) (by int16410)
  change ∀ x, V.mem x K ↔ V.mem x L ∧ ∃ n, V.atPair f n x at kr
  have member (n : V.obj) (nw : V.mem n V.omega) : V.mem (V.app f n) K :=
    (kr _).mpr ⟨(fm.2 n nw).1,n,(fm.2 n nw).2⟩
  obtain ⟨x,xk,min⟩ := least K (fun i h => ((kr i).mp h).1) ⟨_,member _ V.laws.infinity.1.1⟩
  obtain ⟨_,n,nx⟩ := (kr _).mp xk
  have nw := (pair_domain fm nx).1
  exact min _ (member _ (V.laws.infinity.1.2 _ nw)) (map_at fm nx ▸ descent n nw)

/-- Transport the actual selected values and the entire membership
comparison relation. The graph on T reads minima in the image order,
and includes the fixed and moving constants. -/
theorem sharp_actual_em_collapsed_rows
    (mount : SharpEMMount V B Move γ A Fixed Key Words Z α Stock)
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (wo : sharpEMMinima V U O) :
    ∃ Rows L Eval X Q O' C M,
      V.Product G.C Words Rows ∧ V.sub L Rows ∧ V.Map Eval L H ∧ V.Map X L T ∧
      (∀ t, V.mem t L → V.app X t = V.app F (V.app Eval t)) ∧
      V.Map C Fixed L ∧ (∀ i, V.mem i Fixed → V.app X (V.app C i) = i) ∧
      V.Map M B L ∧ (∀ i, V.mem i B → V.app X (V.app M i) = V.app F (V.app Move i)) ∧
      sharpEMMinima V T O' ∧
      (∀ x y, V.mem x H → V.mem y H →
        (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
      (∀ c w x, V.mem c G.C → V.mem w Words →
        let g := V.app α w
        let j := V.ordered c (V.app J g)
        (V.atPair Eval (V.ordered c w) x ↔ V.atPair Plus (V.ordered c g) x) ∧
        (V.atPair X (V.ordered c w) x ↔ V.mem x T ∧ V.atPair R' j x ∧
          ∀ y, V.mem y T → V.atPair R' j y → x = y ∨ V.atPair O' x y)) ∧
      V.Rel L L Q (fun a b => V.mem (V.app Eval a) (V.app Eval b)) ∧
      V.Rel L L Q (fun a b => V.mem (V.app X a) (V.app X b)) ∧
      (∀ D, V.sub D L → (∃ d, V.mem d D) →
        ∃ d, V.mem d D ∧ ∀ e, V.mem e D → ¬ V.atPair Q e d) ∧
      ∀ f, V.Map f V.omega L →
        ¬ ∀ n, V.mem n V.omega → V.atPair Q (V.app f (V.succ n)) (V.app f n) := by
  obtain ⟨Rows,L,Eval,C,M,rows,sub,em,cm,cr,mm,mr,read⟩ := sharp_actual_em_mounted_evaluation mount q
  obtain ⟨O',wo',orr,val⟩ := sharp_actual_em_descend_selector q wo
  obtain ⟨K,r⟩ := V.relate L T (push Eval (V.env F))
    (fun u => ∃ a, V.atPair (u 2) (u 0) a ∧ V.atPair (u 3) a (u 1)) (by int16410)
  change V.Rel L T K (fun t x => ∃ a, V.atPair Eval t a ∧ V.atPair F a x) at r
  obtain ⟨X,xm,xr⟩ := select r (fun t tl => ⟨_,(q.map.2 _ (em.2 _ tl).1).1,
    _,(em.2 t tl).2,(q.map.2 _ (em.2 _ tl).1).2⟩)
  have eq (t : V.obj) (tl : V.mem t L) : V.app X t = V.app F (V.app Eval t) := by
    obtain ⟨a,ta,ax⟩ := xr _ tl
    rw [map_at em ta,map_at q.map ax]
  obtain ⟨Q,qr,least,wf⟩ := sharp_actual_em_comparisons xm
  have qr' : V.Rel L L Q (fun a b => V.mem (V.app Eval a) (V.app Eval b)) := by
    refine ⟨qr.1,fun a b al bl => (qr.2 _ _ al bl).trans ?_⟩
    change V.mem (V.app X a) (V.app X b) ↔ V.mem (V.app Eval a) (V.app Eval b)
    rw [eq _ al,eq _ bl]
    exact q.atomic _ _ (em.2 _ al).1 (em.2 _ bl).1
  refine ⟨Rows,L,Eval,X,Q,O',C,M,rows,sub,em,xm,eq,cm,?_,mm,?_,wo',orr,?_,qr',qr,least,wf⟩
  · intro i ii
    rw [eq _ (cm.2 _ ii).1,cr _ ii]
    rcases (mount.names _).mp ii with h|h
    · rcases (V.mem_succ _ _).mp h with h|h
      · exact q.fixed _ h
      · rw [h,q.bound]
    · rw [h,q.mark]
  · intro i ib
    rw [eq _ (mm.2 _ ib).1,mr _ ib]
  · intro c w x cc ww
    let t := V.ordered c w
    let g := V.app α w
    let i := V.ordered c g
    let j := V.ordered c (V.app J g)
    have gy : V.mem g Y := (q.stock _).mpr
      (sharp_em_map_widen ((mount.full _).mpr ⟨w,ww,rfl⟩) q.hull.seed)
    obtain ⟨dom,edge,_⟩ := read _ _ cc ww
    obtain ⟨nonempty,val'⟩ := val _ _ cc gy
    have hit (tl : V.mem t L) : V.atPair R' j (V.app X t) ∧
        ∀ y, V.mem y T → V.atPair R' j y → V.app X t = y ∨ V.atPair O' (V.app X t) y := by
      have e : V.app Plus i = V.app Eval t :=
        map_at q.hull.choice.map ((edge _).mp (em.2 _ tl).2)
      rw [eq t tl,← e]
      exact (val' (dom.mp tl)).2
    refine ⟨edge x,?_,?_⟩
    · intro tx
      have tl := (pair_domain xm tx).1
      exact map_at xm tx ▸ (show V.mem (V.app X t) T ∧ _ from ⟨(xm.2 _ tl).1,hit tl⟩)
    · rintro ⟨xt,jx,min⟩
      have tl : V.mem t L := dom.mpr (nonempty.mpr ⟨x,xt,jx⟩)
      have yt := (xm.2 _ tl).1
      have ex : V.app X t = x := by
        rcases (hit tl).2 x xt jx with e|yx
        · exact e
        rcases min _ yt (hit tl).1 with e|xy
        · exact e.symm
        exact (wo'.1 _ _ yt xt yx xy).elim
      exact ex ▸ (xm.2 _ tl).2

end IU13B2.Dyadic.InternalTree.Loom
