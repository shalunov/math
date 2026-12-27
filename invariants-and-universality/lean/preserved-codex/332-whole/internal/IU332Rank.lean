import IU332Free
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

variable {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → M.obj}
theorem dTr (h : V A a) : D A fun t => M.isTrans (a t) := by
  unfold Sets.isTrans
  obj311
theorem dOrd (h : V A a) : D A fun t => M.Ordinal (a t) := by
  unfold Sets.Ordinal
  repeat' first | with_reducible apply dTr | step311

macro "adstep" : tactic => `(tactic| first
   | with_reducible apply dOrd | with_reducible apply dTr
   | with_reducible apply vTab | with_reducible apply V.ite | step311)
macro "adfo" : tactic => `(tactic| repeat' adstep)

theorem minimal {p : M.obj → Prop} (B : M.obj) (d : D (base M) p)
    (h : ∃ x, M.mem x B ∧ p x) :
    ∃ x, M.mem x B ∧ p x ∧ ∀ y, M.mem y x → M.mem y B → ¬ p y := by
  obtain ⟨C,mc⟩ := sep B d
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz,k⟩ := M.foundation C (fun e => M.empty_spec x (e ▸ (mc x).mpr hx))
  exact ⟨z,((mc z).mp hz).1,((mc z).mp hz).2,fun y a b c => k _ a ((mc y).mpr ⟨b,c⟩)⟩

def Eval (M : Model.{u}) (D f : M.obj) :=
  M.isTrans D ∧ ∀ x, M.mem x D → M.Ordinal (read M f x) ∧
    ∀ z, M.mem z (read M f x) ↔ ∃ y, M.mem y x ∧ (z = read M f y ∨ M.mem z (read M f y))
def At (M : Model.{u}) (x r : M.obj) :=
  ∃ B f, Eval M B f ∧ M.mem x B ∧ read M f x = r
def Good (M : Model.{u}) (x : M.obj) := ∃ r, At M x r
def rk (M : Model.{u}) (x : M.obj) := pick M.empty (At M x)

theorem dAt (ha : V A a) (hb : V A b) : D A fun t => At M (a t) (b t) := by
  unfold At Eval
  adfo
theorem dGood (h : V A a) : D A fun t => Good M (a t) := D.ex (dAt h.up (V.last _))
theorem vrk (h : V A a) : V A fun t => rk M (a t) :=
  V.pick (V.const _) (dAt h.up (V.last _))

variable {x y r s T : M.obj}
theorem uniqueAt (h : At M x r) (k : At M x s) : r = s := by
  obtain ⟨B,f,hf,hx,rfl⟩ := h
  obtain ⟨C,g,hg,kx,rfl⟩ := k
  apply byContradiction
  intro d
  obtain ⟨u,hu,⟨cu,ne⟩,m⟩ := minimal (p:=fun z => M.mem z C ∧ read M f z ≠ read M g z)
    B (by adfo) ⟨x,hx,kx,d⟩
  apply ne
  apply M.ext
  intro z
  rw [(hf.2 _ hu).2,(hg.2 _ cu).2]
  apply exists_congr
  intro w
  apply and_congr_right
  intro wu
  have e := byContradiction fun n => m w wu (hf.1 _ hu _ wu) ⟨hg.1 _ cu _ wu,n⟩
  rw [e]

theorem rankAt (h : At M x r) : rk M x = r :=
  pick_spec h (fun _ k => uniqueAt k h)
theorem down (h : Good M x) (hy : M.mem y x) : Good M y := by
  obtain ⟨_,B,f,hf,hx,_⟩ := h
  exact ⟨_,B,f,hf,hf.1 _ hx _ hy,rfl⟩
theorem law (h : Good M x) : M.Ordinal (rk M x) ∧
    ∀ z, M.mem z (rk M x) ↔ ∃ y, M.mem y x ∧ (z = rk M y ∨ M.mem z (rk M y)) := by
  obtain ⟨_,B,f,hf,hx,rfl⟩ := h
  rw [rankAt (show At M x (read M f x) from ⟨B,f,hf,hx,rfl⟩)]
  refine ⟨(hf.2 _ hx).1,fun z => ((hf.2 _ hx).2 z).trans (exists_congr fun w =>
    and_congr_right fun hw => ?_)⟩
  rw [rankAt (show At M w (read M f w) from ⟨B,f,hf,hf.1 _ hx _ hw,rfl⟩)]

theorem ranked (tr : M.isTrans T) (hx : M.mem x T) : Good M x := by
  apply byContradiction
  intro bad
  obtain ⟨u,hu,no,m⟩ := minimal (p:=fun z => ¬ Good M z) T
    (dGood (V.root M)).neg ⟨x,hx,bad⟩
  have kids (y) (hy : M.mem y u) : Good M y := byContradiction (m y hy (tr u hu y hy))
  obtain ⟨B,hB⟩ := IU823FO.replace (M:=M) (f:=fun z => M.succ (rk M z)) u
    (by unfold Sets.succ Sets.singleton; repeat' first | with_reducible apply vrk | adstep)
  let b := M.sUnion B
  have ob : M.Ordinal b := union_ordinals fun z hz => by
    obtain ⟨w,hw,rfl⟩ := (hB z).mp hz
    exact ordinal_succ (law (kids w hw)).1
  obtain ⟨C,hC⟩ := sep (M:=M) (p:=fun z => z = u ∨ Good M z) T
    (by repeat' first | with_reducible apply dGood | adstep)
  obtain ⟨g,_,hg⟩ := map_exists (M:=M) (f:=fun z => if z = u then b else rk M z) C
    (by repeat' first | with_reducible apply vrk | adstep)
  have cg (z) (hz : M.mem z C) (good : Good M z) : read M g z = rk M z :=
    (hg z hz).trans (ite_eq_right (fun (e : z = u) => no (e ▸ good)))
  have all (z) (hz : M.mem z C) (w) (hw : M.mem w z) : M.mem w C ∧ Good M w := by
    obtain ⟨zt,zz⟩ := (hC z).mp hz
    have gw : Good M w := zz.elim (fun e => kids w (e ▸ hw)) fun p => down p hw
    exact ⟨(hC w).mpr ⟨tr z zt w hw,.inr gw⟩,gw⟩
  apply no
  refine ⟨_,C,g,⟨fun z hz w hw => (all z hz w hw).1,?_⟩,(hC u).mpr ⟨hu,.inl rfl⟩,rfl⟩
  intro z hz
  have eq (w) (hw : M.mem w z) := cg w (all z hz w hw).1 (all z hz w hw).2
  rcases ((hC z).mp hz).2 with rfl | gz
  · rw [hg _ hz,ite_eq_left rfl]
    refine ⟨ob,fun p => (M.union_spec _ _).trans ⟨?_,?_⟩⟩
    · rintro ⟨t,ht,hp⟩
      obtain ⟨w,hw,rfl⟩ := (hB _).mp ht
      exact ⟨w,hw,by rw [eq w hw]; exact ((in_succ_ordinal _ _ _).mp hp).symm⟩
    · rintro ⟨w,hw,hp⟩
      rw [eq w hw] at hp
      exact ⟨_,(hB _).mpr ⟨w,hw,rfl⟩,(in_succ_ordinal _ _ _).mpr hp.symm⟩
  · rw [cg z hz gz]
    refine ⟨(law gz).1,fun p => ((law gz).2 p).trans (exists_congr fun w =>
      and_congr_right fun hw => ?_)⟩
    rw [eq w hw]

theorem rank_lt (h : Good M x) (hy : M.mem y x) : M.mem (rk M y) (rk M x) :=
  ((law h).2 _).mpr ⟨y,hy,.inl rfl⟩

end IU332AD
