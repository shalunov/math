import GraphPerfect621

open IU16410 IU823FO IU622F
namespace IU621.Recipient
universe u
set_option maxHeartbeats 1200000
variable {M : Sets.{u}} {mode : IU622.Mode} {P T U i x a b y : M.obj}

/-- The one selector in the graph representation. Its domain is the
literal untagged union of the classes, including across equal rows. -/
def GraphSelector (L : IU622.Data M mode) : Prop :=
  ∃ S s, (∀ a, M.mem a S ↔ ∃ i x, M.mem i L.κ ∧ M.mem x L.C ∧
    IU622.ClassOf M L.E L.C i x a) ∧ M.Map s S L.C ∧
      ∀ a, M.mem a S → M.mem (M.app s a) a

theorem rowRead (L : IU622.Data M mode) (h : ZF M) (_hi : M.mem i L.κ)
    (ca : IU622.ClassOf M L.E L.C i x a) :
    ∀ z, M.mem z a ↔ M.mem z L.C ∧ M.atPair (M.app L.E i) x z := by
  obtain ⟨e,t,u⟩ := ca
  rw [(h.map_eval L.relations t).2]
  exact u

theorem rowUnique (L : IU622.Data M mode) (h : ZF M) (hi : M.mem i L.κ)
    (hx : M.mem x L.C) (hy : M.mem y L.C)
    (ca : IU622.ClassOf M L.E L.C i x a) (cb : IU622.ClassOf M L.E L.C i y b)
    {z : M.obj} (za : M.mem z a) (zb : M.mem z b) : a = b := by
  obtain ⟨_,sym,tr⟩ := L.equivalences i hi
  have u := rowRead L h hi ca
  have v := rowRead L h hi cb
  obtain ⟨hz,xz⟩ := (u _).mp za
  have yz := ((v _).mp zb).2
  have xy := tr _ _ _ hx hz hy xz (sym _ _ hy hz yz)
  apply h.ext
  intro t
  rw [u,v]
  exact and_congr_right fun ht => ⟨tr _ _ _ hy hx ht (sym _ _ hx hy xy),tr _ _ _ hx hy ht xy⟩

theorem restrictionPair (L : IU622.Data M mode) (h : ZF M)
    (e : IU622.Restriction M L.E L.C L.κ P T) (t : M.atPair T i a) :
    M.mem i L.κ ∧ ∃ x, M.mem x P ∧ IU622.ClassOf M L.E L.C i x a := by
  obtain ⟨_,x,_,hi,hx,c,u⟩ := (e _).mp t
  obtain ⟨rfl,rfl⟩ := h.ordered_inj u
  exact ⟨hi,x,hx,c⟩

theorem selectedInjection (L : IU622.Data M mode) (h : ZF M) (sel : GraphSelector L)
    (sub : M.sub P L.C) (e : IU622.Restriction M L.E L.C L.κ P T)
    (u : Product M L.κ L.C U) : TaggedInj M T U := by
  obtain ⟨S,s,hs,ms,choose⟩ := sel
  have dom (i a) (t : M.atPair T i a) : M.mem a S := by
    obtain ⟨hi,x,hx,ca⟩ := restrictionPair L h e t
    exact (hs _).mpr ⟨i,x,hi,sub _ hx,ca⟩
  have pa : Paired M T := by
    intro t ht
    obtain ⟨i,_,a,_,_,_,v⟩ := (e _).mp ht
    exact ⟨i,a,v⟩
  apply h.taggedInj T U pa (R := fun _ => M.atPair s)
  · exact fun X _ _ _ _ hx hy => Ctx.edge h (X.const _) hx hy
  · intro i a t
    obtain ⟨hz,v⟩ := ms.2 _ (dom _ _ t)
    exact ⟨_,(u.pair h).mpr ⟨(restrictionPair L h e t).1,hz⟩,v⟩
  · exact fun _ _ _ _ _ _ _ v w => (h.map_eval ms v).2.symm.trans (h.map_eval ms w).2
  · intro i a b z ta tb _ v w
    obtain ⟨hi,x,hx,ca⟩ := restrictionPair L h e ta
    obtain ⟨_,y,hy,cb⟩ := restrictionPair L h e tb
    exact rowUnique L h hi (sub _ hx) (sub _ hy) ca cb
      ((h.map_eval ms v).2 ▸ choose _ (dom _ _ ta) : M.mem z a)
      ((h.map_eval ms w).2 ▸ choose _ (dom _ _ tb) : M.mem z b)

theorem independentInjection (L : IU622.Data M mode) (h : ZF M)
    (sub : M.sub P L.C) (e : IU622.Restriction M L.E L.C L.κ P T)
    (u : Product M L.κ L.C U) {j : M.obj} (mj : M.Map j L.C P)
    (ind : ∀ x y, M.mem x L.C → M.mem y L.C → x ≠ y →
      ∀ i, M.mem i L.κ → ¬ M.atPair (M.app L.E i) (M.app j x) (M.app j y)) :
    TaggedInj M U T := by
  let R := fun (_ x a : M.obj) => ∃ z, M.atPair j x z ∧ M.mem z a
  have ev {i x a} (v : R i x a) : M.mem (M.app j x) a := by
    obtain ⟨z,hz,t⟩ := v
    rw [(h.map_eval mj hz).2]
    exact t
  apply h.taggedInj U T u.paired (R := R)
  · intro X _ _ _ _ v w
    unfold R
    apply Ctx.ex
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift v) X.head) (Ctx.mem X.head (Ctx.lift w))
  · intro i x t
    obtain ⟨hi,hx⟩ := (u.pair h).mp t
    obtain ⟨hz,v⟩ := mj.2 _ hx
    obtain ⟨a,ea⟩ := h.sep L.C (P := M.atPair (M.app L.E i) (M.app j x))
      (fun X _ k => Ctx.edge h (X.const _) (X.const _) k)
    exact ⟨a,(e _).mpr ⟨i,_,a,hi,hz,⟨_,(L.relations.2 _ hi).2,ea⟩,rfl⟩,_,v,
      (ea _).mpr ⟨sub _ hz,(L.equivalences i hi).1 _ (sub _ hz)⟩⟩
  · intro i x a b _ ta tb v w
    obtain ⟨hi,l,hl,ca⟩ := restrictionPair L h e ta
    obtain ⟨_,r,hr,cb⟩ := restrictionPair L h e tb
    exact rowUnique L h hi (sub _ hl) (sub _ hr) ca cb (ev (i := i) v) (ev (i := i) w)
  · intro i x y a tx ty ta v w
    obtain ⟨hi,l,hl,ca⟩ := restrictionPair L h e ta
    obtain ⟨_,sym,tr⟩ := L.equivalences i hi
    have r := rowRead L h hi ca
    obtain ⟨hx,lx⟩ := (r _).mp (ev (i := i) v)
    obtain ⟨hy,ly⟩ := (r _).mp (ev (i := i) w)
    exact Classical.byContradiction fun ne =>
      ind x y ((u.pair h).mp tx).2 ((u.pair h).mp ty).2 ne i hi
        (tr _ _ _ hx (sub _ hl) hy (sym _ _ (sub _ hl) hx lx) ly)

section
variable {B : Model.{u}} [iu : IU611.ZF (native B)] {A D V K : B.obj}

theorem toProduct (L : IU622.Data (native B) mode) (ad : IU611.AD (native B))
    (sel : GraphSelector L) (p : IU622F.Perfect B L.C V)
    (t : IU622.Restriction (native B) L.E L.C L.κ V A) :
    IU622F.ToProduct B L.κ L.C A := by
  have h := from611 (native B)
  obtain ⟨j,mj,ind⟩ := graphCopy L ad p
  obtain ⟨U,u⟩ := h.product L.κ L.C
  obtain ⟨f,b⟩ := h.taggedBij u.paired (selectedInjection L h sel p.1 t u)
    (independentInjection L h p.1 t u mj ind)
  exact ⟨U,f,u,b⟩

theorem transfer (L : IU622.Data (native B) mode) (ad : IU611.AD (native B))
    (sel : GraphSelector L) (p : IU622F.Perfect B L.C V) (k : IU622F.Perfect B L.C K)
    (t : IU622.Restriction (native B) L.E L.C L.κ V A)
    (w : IU622.Restriction (native B) L.E L.C L.κ K D) :
    (native B).Equinum A L.D ∧ (L.κ ≠ B.empty → (native B).Equinum D L.D) :=
  IU622F.cardinal_transfer L (toProduct L ad sel (IU622F.cantor_perfect L.cantor) L.tagged)
    (toProduct L ad sel p t) (fun _ => toProduct L ad sel k w)
end
end IU621.Recipient
