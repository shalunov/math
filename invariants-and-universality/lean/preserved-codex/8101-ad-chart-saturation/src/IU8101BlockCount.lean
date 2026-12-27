import IU8101BlockEdge

/-! Injection of a fixed finite-block class into the model's omega.
Internal induction introduces one coordinate enumeration in a successor
proof only. The bound may be nonstandard. -/
open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 5100

def rank (M : Model.{u}) (l y : M.obj) :=
  pick 0 (Machine.Smallest (fun i : N M => read M l i.v = y))

theorem rankN (l : M.obj) {y : Γ → M.obj} (v : V A y) :
    Num A (fun a => rank M l (y a)) := by
  unfold rank Machine.Smallest
  apply Num.pick
  fd

theorem rank_spec {l y : M.obj} (h : ∃ i : N M, read M l i.v = y) :
    read M l (rank M l y).v = y := by
  obtain ⟨i,hi⟩ := Machine.least (P:=fun j => read M l j.v = y) (by fd) h
  have e : rank M l y = i := pick_spec (p:=Machine.Smallest (fun j => read M l j.v = y))
    hi (fun _ u => Machine.Smallest.eq u hi)
  rw [e]
  exact hi.1

def Finer (M : Model.{u}) (T I : M.obj) (n : N M) :=
  ∃ g, ∀ y z, M.mem y T → M.mem z T → asN M (read M g y) = asN M (read M g z) →
    ∀ i : N M, i < n → M.mem i.v I → read M y i.v = read M z i.v

variable {X Dm C R E I T x : M.obj}

theorem refine_block
    (lists : ∀ i : N M, M.mem i.v I → ∃ l, ∀ y, M.mem y T →
      ∃ j : N M, read M l j.v = read M y i.v) (n : N M) : Finer M T I n := by
  apply D.ind (r:=Finer M T I) _ _ _ n
  · unfold Finer
    fd
  · exact ⟨M.empty,fun _ _ _ _ _ i hi => (lt0 i hi).elim⟩
  rintro k ⟨g,ih⟩
  by_cases a : M.mem k.v I
  · obtain ⟨l,h⟩ := lists k a
    let u (y) := cp (asN M (read M g y)) (rank M l (read M y k.v))
    have t := tab_spec T ((Num.norm ((V.const g).rd (V.root M))).cp
      (rankN l ((V.root M).rd (V.const k.v)))).v
    refine ⟨tab M T (fun y => (u y).v),fun y z hy hz e i hi b => ?_⟩
    have te (w) (hw : M.mem w T) : asN M (read M (tab M T (fun y => (u y).v)) w) = u w := by
      exact (congrArg (asN M) (t.2 w hw)).trans (asN_v _)
    rw [te _ hy,te _ hz] at e
    obtain ⟨j,r⟩ := cp_inj e
    rcases ltS.mp hi with rfl|w
    · exact (rank_spec (h y hy)).symm.trans
        ((congrArg (fun m : N M => read M l m.v) r).trans (rank_spec (h z hz)))
    exact ih y z hy hz j i w b
  · refine ⟨g,fun y z hy hz e i hi b => ?_⟩
    rcases ltS.mp hi with rfl|w
    · exact (a b).elim
    exact ih y z hy hz e i w b

theorem class_injection (h : CBER M X Dm C R E) (n : N M) (u : M.sub I (initial M n.v))
    (hx : M.mem x (Part M X I)) :
    ∃ g, ∀ y z, M.mem y (Part M X I) → M.mem z (Part M X I) →
      q M X E I x = q M X E I y → q M X E I x = q M X E I z →
      asN M (read M g y) = asN M (read M g z) → y = z := by
  have sub : M.sub I M.omega := fun i hi => prefix_sub n i (u i hi)
  have defn : D (base M) (fun y => q M X E I x = q M X E I y) :=
    (V.const _).eq (qV (V.const X) (V.const E) (V.const I) (V.root M))
  obtain ⟨W,e⟩ := sep (Part M X I) defn
  have l (i : N M) (a : M.mem i.v I) : ∃ f, ∀ y, M.mem y W →
      ∃ j : N M, read M f j.v = read M y i.v := by
    obtain ⟨f,_,b⟩ := h.countable i _ (((mem_part _ _ _ _).mp hx).2 _ a)
    refine ⟨f,fun y hy => ?_⟩
    obtain ⟨m,k⟩ := (e _).mp hy
    exact (b _).mp ⟨((mem_part _ _ _ _).mp m).2 _ a,(q_eq h.family sub hx m).mp k _ a⟩
  obtain ⟨g,t⟩ := refine_block l n
  refine ⟨g,fun y z hy hz ky kz b => ?_⟩
  apply On.ext ((mem_part _ _ _ _).mp hy).1 ((mem_part _ _ _ _).mp hz).1
  intro j hj
  let i : N M := ⟨j,sub j hj⟩
  exact t y z ((e _).mpr ⟨hy,ky⟩) ((e _).mpr ⟨hz,kz⟩) b i ((lt_prefix n i).mp (u j hj)) hj

theorem block_countable (h : CBER M X Dm C R E) (n : N M) (u : M.sub I (initial M n.v))
    (r : Real M) : AtMostCountable M (fun s => BlockEdge M X Dm C R E I r.v s.v) := by
  have a : M.sub I M.omega := fun i hi => prefix_sub n i (u i hi)
  by_cases t : ArrayTest M Dm C R I r.v
  · obtain ⟨hx,rx⟩ := array_spec h.codes a r.sub t
    obtain ⟨g,j⟩ := class_injection h n u hx
    have f := tab_spec (M.power M.omega)
      ((V.const g).rd (unpackV X Dm C I (V.root M)))
    refine ⟨tab M (M.power M.omega) (fun x => read M g (unpack M X Dm C I x)),fun y z hy hz eq => ?_⟩
    obtain ⟨ay,ey⟩ := array_spec h.codes a y.sub ⟨hy.2.1,fun i hi => (hy.2.2 i hi).1.2⟩
    obtain ⟨az,ez⟩ := array_spec h.codes a z.sub ⟨hz.2.1,fun i hi => (hz.2.2 i hi).1.2⟩
    have dy := (block_packed h a hx ay).mp (by rwa [rx,ey])
    have dz := (block_packed h a hx az).mp (by rwa [rx,ez])
    rw [f.2 _ ((M.power_spec _ _).mpr y.sub),f.2 _ ((M.power_spec _ _).mpr z.sub)] at eq
    exact Real.ext (ey.symm.trans ((congrArg (pack M Dm C I)
      (j _ _ ay az dy dz eq)).trans ez))
  · exact ⟨M.empty,fun _ _ b => (t ⟨b.1,fun i hi => (b.2.2 i hi).1.1⟩).elim⟩

end IU8101.FO
