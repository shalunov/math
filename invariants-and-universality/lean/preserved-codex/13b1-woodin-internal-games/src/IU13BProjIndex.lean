import IU13BProjDecode

/-! Each common prefix length selects a single natural index before the
real parameter is supplied. Its bit is the entire test at that length. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}

variable {s' t' p' q' z' i j j' : M.obj}

def Query (M : ZFCModel.{u}) (o d x y a b n j : M.obj) :=
  ∃ s t p q z, Packet M o n s t p q z ∧ PrefixFits M n s t p q x y a b ∧ M.atPair d z j

theorem dQuery (M : ZFCModel.{u}) (o d x y a b n j : Nat) :
    M.D (fun u => Query M (u o) (u d) (u x) (u y) (u a) (u b) (u n) (u j)) := by
  unfold Query
  repeat first | apply dPacket | apply dPrefixFits | apply D.atPair | apply D.both | apply D.some

theorem word_agreement (s0 : M.sub s n) (s1 : M.sub s' n)
    (h : same M n x s) (k : same M n x s') : s = s' := by
  apply M.laws.ext
  intro i
  exact ⟨fun w => (k _ (s0 _ w)).mp ((h _ (s0 _ w)).mpr w),
    fun w => (h _ (s1 _ w)).mp ((k _ (s1 _ w)).mpr w)⟩

theorem query_unique (m : Numbering M d) (ma : M.Map a M.omega M.omega)
    (mb : M.Map b M.omega M.omega) (h : Query M M.omega d x y a b n j)
    (h' : Query M M.omega d x y a b n j') : j = j' := by
  obtain ⟨_,md,_,_⟩ := m
  obtain ⟨s,t,p,q,z,w,⟨hs,ht,hp,hq⟩,e⟩ := h
  obtain ⟨s',t',p',q',z',w',⟨hs',ht',hp',hq'⟩,e'⟩ := h'
  obtain rfl := word_agreement w.2.1 w'.2.1 hs hs'
  obtain rfl := word_agreement w.2.2.1 w'.2.2.1 ht ht'
  obtain rfl := prefix_unique ma ma w.2.2.2.1 w'.2.2.2.1 hp hp' (fun _ _ => rfl)
  obtain rfl := prefix_unique mb mb w.2.2.2.2.1 w'.2.2.2.2.1 hq hq' (fun _ _ => rfl)
  obtain rfl := (packet_eq w).trans (packet_eq w').symm
  exact (map_at md e).symm.trans (map_at md e')

theorem query_total (m : Numbering M d) (x y : M.obj)
    (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega) (hn : M.mem n M.omega) :
    ∃ j, M.mem j M.omega ∧ Query M M.omega d x y a b n j := by
  obtain ⟨_,md,_,dom⟩ := m
  obtain ⟨s,t,p,q,z,w,u⟩ := packet_at x y ma mb hn
  obtain ⟨mj,j'⟩ := md.2 _ ((dom _).mpr ⟨n,s,t,p,q,w⟩)
  exact ⟨_,mj,s,t,p,q,z,w,u,j'⟩

theorem query_local {x' y' a' b' : M.obj}
    (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega)
    (ma' : M.Map a' M.omega M.omega) (mb' : M.Map b' M.omega M.omega)
    (sx : same M n x x') (sy : same M n y y') (ea : extendsAt M n a a') (eb : extendsAt M n b b')
    (h : Query M M.omega d x y a b n j) : Query M M.omega d x' y' a' b' n j := by
  obtain ⟨s,t,p,q,z,w,⟨hs,ht,hp,hq⟩,e⟩ := h
  exact ⟨s,t,p,q,z,w,⟨fun _ hi => (sx _ hi).symm.trans (hs _ hi),
    fun _ hi => (sy _ hi).symm.trans (ht _ hi),prefix_lift ma ma' w.2.2.2.1 hp ea,
    prefix_lift mb mb' w.2.2.2.2.1 hq eb⟩,e⟩

theorem query_sequence (m : Numbering M d) (x y : M.obj)
    (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega) :
    ∃ G, M.Map G M.omega M.omega ∧
      (∀ n, M.mem n M.omega → Query M M.omega d x y a b n (M.app G n)) ∧
      ∀ r, Hit M M.omega d r x y a b ↔ ∃ n, M.mem n M.omega ∧ M.mem (M.app G n) r := by
  obtain ⟨W,h⟩ := M.relate M.omega M.omega
    (push M.omega (push d (push x (push y (push a (M.env b))))))
    (fun t => Query M (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 0) (t 1)) (by apply dQuery)
  change M.Rel M.omega M.omega W (Query M M.omega d x y a b) at h
  obtain ⟨G,mg,k⟩ := select h fun _ hn => query_total m x y ma mb hn
  refine ⟨G,mg,k,?_⟩
  intro r
  constructor
  · rintro ⟨i,s,t,p,q,z,j,w,u,e,v⟩
    have eq := query_unique m ma mb (k i w.1) ⟨s,t,p,q,z,w,u,e⟩
    exact ⟨i,w.1,eq.symm ▸ v⟩
  · rintro ⟨i,hi,v⟩
    obtain ⟨s,t,p,q,z,w,u,e⟩ := k i hi
    exact ⟨i,s,t,p,q,z,_,w,u,e,v⟩

end IU13B.ModelBT.Wadge.Projective
