import IU13BNativeSynchronizedGroundWF

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def PackedLevelRead (M : ZFCModel.{0}) (n l r z a x f y : M.obj) :=
  ∃ L R Z A X G, y = PackNode M n L R Z A X G ∧
    BitsAt M l n L ∧ BitsAt M r n R ∧ BitsAt M z n Z ∧ BitsAt M a n A ∧ BitsAt M x n X ∧ M.sub G f

theorem packed_level_read_definable (M : ZFCModel.{0}) (n l r z a x f y : Nat) :
    M.D (fun s => PackedLevelRead M (s n) (s l) (s r) (s z) (s a) (s x) (s f) (s y)) := by
  unfold PackedLevelRead BitsAt
  apply D.some; apply D.some; apply D.some; apply D.some; apply D.some; apply D.some
  apply D.both
  · exact pack_node_definable M (y+6) (n+6) 5 4 3 2 1 0
  sets16410

theorem packed_level_read_track {n l r z a x f y : M.obj}
    (q : PackedLevelRead M n l r z a x f y) :
    ∃ p : PackedTrack M, y = p.code ∧ p.n = n ∧ p.reads l r z a x f := by
  obtain ⟨L,R,Z,A,X,G,h,rr⟩ := q
  exact ⟨⟨n,L,R,Z,A,X,G⟩,h,rfl,rr⟩

theorem packed_branch_select_levels {T κ l r : M.obj} (h : PackedGameBranch M κ T l r) :
    ∃ z a x f S, M.Map f M.omega κ ∧ M.Map S M.omega T ∧
      ∀ n, M.mem n M.omega → PackedLevelRead M n l r z a x f (M.app S n) := by
  obtain ⟨z,a,x,f,_,_,_,fm,run⟩ := h
  obtain ⟨S,s⟩ := M.relate M.omega T (push l (push r (push z (push a (push x (M.env f))))))
    (fun s => PackedLevelRead M (s 0) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 1))
    (packed_level_read_definable M 0 5 6 7 8 9 10 1)
  change M.Rel M.omega T S (fun n y => PackedLevelRead M n l r z a x f y) at s
  obtain ⟨F,Fm,Fread⟩ := select s (by
    intro n nw
    obtain ⟨L,R,Z,A,X,G,l',r',z',a',x',g',q⟩ := run _ nw
    exact ⟨_,q,_,_,_,_,_,_,rfl,l',r',z',a',x',g'⟩)
  exact ⟨z,a,x,f,F,fm,Fm,Fread⟩

private theorem packed_reads_next {κ T l r z a x f : M.obj}
    (fm : M.Map f M.omega κ) (tt : PackedTracks M κ T)
    (p q : PackedTrack M) (pm : M.mem p.code T) (qm : M.mem q.code T)
    (next : q.n = M.succ p.n) (pr : p.reads l r z a x f) (qr : q.reads l r z a x f) :
    p.next q := by
  have sub : M.sub p.n q.n := fun i hi => next.symm ▸ (M.mem_succ _ _).mpr (.inl hi)
  have bits {t old new : M.obj} (a : BitsAt M t p.n old) (b : BitsAt M t q.n new) :
      BitsAt M new p.n old := ⟨a.1,fun i ip => (a.2 _ ip).trans (b.2 _ (sub _ ip)).symm⟩
  obtain ⟨p',eqp,pok⟩ := tt _ pm
  obtain ⟨q',eqq,qok⟩ := tt _ qm
  have hp : p.ok κ := PackedTrack.code_inj eqp ▸ pok
  have hq : q.ok κ := PackedTrack.code_inj eqq ▸ qok
  refine ⟨next,bits pr.1 qr.1,bits pr.2.1 qr.2.1,bits pr.2.2.1 qr.2.2.1,
    bits pr.2.2.2.1 qr.2.2.2.1,bits pr.2.2.2.2.1 qr.2.2.2.2.1,?_⟩
  intro u ug
  obtain ⟨i,ip,rfl⟩ := hp.2.2.2.2.2.2.1 _ ug
  have j := hq.2.2.2.2.2.2.2 _ (sub _ ip)
  have e := (map_at fm (pr.2.2.2.2.2 _ ug)).symm.trans (map_at fm (qr.2.2.2.2.2 _ j.2))
  exact e ▸ j.2

private theorem packed_bits_unique {x n a b : M.obj} (h : BitsAt M x n a) (k : BitsAt M x n b) :
    a = b := by
  apply M.laws.ext
  intro i
  exact ⟨fun hi => (k.2 _ (h.1 _ hi)).mpr ((h.2 _ (h.1 _ hi)).mp hi),
    fun hi => (h.2 _ (k.1 _ hi)).mpr ((k.2 _ (k.1 _ hi)).mp hi)⟩

/-- A genuine pair of branches over the same model reals yields a
single internal descending sequence in the literal synchronized stock. -/
theorem actual_synchronized_branch_descent {κ T U H J l r : M.obj}
    (h : ∀ w, M.mem w H ↔ SynchronizedNode M T U w)
    (j : M.Rel H H J (SynchronizedNext M))
    (t : PackedTracks M κ T) (u : PackedTracks M κ U)
    (first : PackedGameBranch M κ T l r) (second : PackedGameBranch M κ U l r) :
    ∃ S, M.Map S M.omega H ∧
      ∀ n, M.mem n M.omega → M.atPair J (M.app S (M.succ n)) (M.app S n) := by
  obtain ⟨z,a,x,f,F,fm,Fm,Fr⟩ := packed_branch_select_levels first
  obtain ⟨Z,A,X,g,G,gm,Gm,Gr⟩ := packed_branch_select_levels second
  have stock n (nw : M.mem n M.omega) :
      M.mem (M.ordered (M.app F n) (M.app G n)) H := by
    obtain ⟨p,eq,pn,pr⟩ := packed_level_read_track (Fr _ nw)
    obtain ⟨q,eq',qn,qr⟩ := packed_level_read_track (Gr _ nw)
    have pl := packed_bits_unique (pn ▸ pr.1) (qn ▸ qr.1)
    have rq := packed_bits_unique (pn ▸ pr.2.1) (qn ▸ qr.2.1)
    exact (h _).mpr ⟨p,q,eq ▸ (Fm.2 _ nw).1,eq' ▸ (Gm.2 _ nw).1,
      congrArg₂ M.ordered eq eq',pn.trans qn.symm,pl,rq⟩
  obtain ⟨S,s⟩ := M.relate M.omega H (push F (M.env G))
    (fun a => ∃ b c, M.atPair (a 2) (a 0) b ∧ M.atPair (a 3) (a 0) c ∧
      a 1 = M.ordered b c) (by sets16410)
  change M.Rel M.omega H S (fun n r => ∃ b c, M.atPair F n b ∧ M.atPair G n c ∧ r = M.ordered b c) at s
  obtain ⟨sm,rr⟩ := s.map (by
    intro n nw
    refine ⟨_,stock _ nw,⟨_,_,(Fm.2 _ nw).2,(Gm.2 _ nw).2,rfl⟩,?_⟩
    rintro r _ ⟨b,c,bf,cg,eq⟩
    rwa [←map_at Fm bf,←map_at Gm cg] at eq)
  have ev n (nw : M.mem n M.omega) : M.app S n = M.ordered (M.app F n) (M.app G n) := by
    obtain ⟨b,c,bf,cg,eq⟩ := rr _ nw
    rwa [←map_at Fm bf,←map_at Gm cg] at eq
  refine ⟨S,sm,?_⟩
  intro n nw
  have ns := M.laws.infinity.1.2 _ nw
  apply (j.2 _ _ (sm.2 _ ns).1 (sm.2 _ nw).1).mpr
  obtain ⟨p,ep,pn,pr⟩ := packed_level_read_track (Fr _ nw)
  obtain ⟨q,eq,qn,qr⟩ := packed_level_read_track (Fr _ ns)
  obtain ⟨P,eP,Pn,Pr⟩ := packed_level_read_track (Gr _ nw)
  obtain ⟨Q,eQ,Qn,Qr⟩ := packed_level_read_track (Gr _ ns)
  rw [ev _ ns,ev _ nw,ep,eq,eP,eQ,synchronized_next_iff]
  exact ⟨packed_reads_next fm t _ _ (ep ▸ (Fm.2 _ nw).1) (eq ▸ (Fm.2 _ ns).1)
    (qn.trans (congrArg M.succ pn.symm)) pr qr,
    packed_reads_next gm u _ _ (eP ▸ (Gm.2 _ nw).1) (eQ ▸ (Gm.2 _ ns).1)
    (Qn.trans (congrArg M.succ Pn.symm)) Pr Qr⟩

end IU13B1.NativeProjection

