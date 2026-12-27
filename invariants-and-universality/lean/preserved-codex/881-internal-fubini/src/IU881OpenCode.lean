import IU881Choose
/-! The original open tests need not themselves be sequences of
naturals. Recover a real code without changing any hit or budget. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def word (n : N M) (w : M.obj) := tab n (bit (view M w))

theorem wordN (d : Num A i) (v : V A f) : Num A fun z => word (i z) (f z) :=
  d.tab (RV.view v).bit

theorem word_unique (u : M.sub X n.v) (v : M.sub Y m.v) (h : word n X = word m Y) :
    n = m ∧ X = Y := by
  have e := congrArg lo h
  unfold word tab at e
  rw [lo_cp,lo_cp] at e
  subst m
  refine ⟨rfl,word_eq (fun i hi => ?_) u v⟩
  have t := congrArg (fun k => look k i) h
  unfold word at t
  rw [look_tab (bitIn _) hi,look_tab (bitIn _) hi] at t
  let x : Real M := ⟨X,fun a ha => Slots.nat_sub n a (u _ ha)⟩
  let y : Real M := ⟨Y,fun a ha => Slots.nat_sub n a (v _ ha)⟩
  change bit (view M x.v) i = bit (view M y.v) i at t
  rw [view_eq,view_eq] at t
  change M.mem i.v x.v ↔ M.mem i.v y.v
  unfold bit at t
  by_cases a : M.mem i.v x.v <;> by_cases b : M.mem i.v y.v <;>
    simp [a,b,nz,Ne.symm nz] at t ⊢

def packOpen (M : Model.{u}) (O : M.obj) :=
  cut M M.omega fun t => ∃ (n : N M) (w : M.obj),
    M.sub w n.v ∧ M.mem (M.ordered n.v w) O ∧ t = (word n w).v

theorem pack_member (O t : M.obj) :
    M.mem t (packOpen M O) ↔ M.mem t M.omega ∧ ∃ (n : N M) (w : M.obj),
      M.sub w n.v ∧ M.mem (M.ordered n.v w) O ∧ t = (word n w).v := by
  apply mem_cut; repeat' first | with_reducible apply wordN | fs881

def token (M : Model.{u}) (O : M.obj) : Real M :=
  ⟨packOpen M O,fun _ h => ((pack_member _ _).mp h).1⟩

def unpack (x : Real M) :=
  cut M (cross M M.omega (M.power M.omega)) fun t =>
    ∃ (n : N M) (w : M.obj), t = M.ordered n.v w ∧ M.mem (word n w).v x.v

theorem unpackV (h : RV A r) : V A fun t => unpack (r t) := by
  apply vcut (V.const _)
  apply D.exN; apply D.ex; apply D.and; · fd
  exact (wordN (Num.norm (V.last _).up) (V.last _)).v.mem h.up.up.up.v

theorem coded_word (O : M.obj) (h : M.sub w n.v) :
    M.mem (M.ordered n.v w) (unpack (token M O)) ↔ M.mem (M.ordered n.v w) O := by
  unfold unpack
  rw [mem_cut _ (by repeat' first | with_reducible apply wordN | fs881)]
  constructor
  · rintro ⟨_,i,u,e,t⟩
    obtain ⟨a,rfl⟩ := op_inj (M:=M) e
    obtain rfl := N.ext a
    obtain ⟨_,j,v,p,b,q⟩ := (pack_member _ _).mp t
    obtain ⟨rfl,rfl⟩ := word_unique h p (N.ext q)
    exact b
  · intro t
    exact ⟨in_cross n.ok ((M.power_spec _ _).mpr (fun _ a => Slots.nat_sub n _ (h _ a))),
      n,w,rfl,(pack_member _ _).mpr ⟨(word _ _).ok,n,w,h,t,rfl⟩⟩

theorem coded_hit (O t : M.obj) (n : N M) :
    hit M (unpack (token M O)) t n ↔ hit M O t n := by
  apply exists_congr; intro w
  apply and_congr_left; intro e; exact coded_word _ e.1

theorem coded_seen (O t : M.obj) (n : N M) :
    seen M (unpack (token M O)) t n ↔ seen M O t n := by
  simp only [seen,coded_hit]

theorem coded_budget (O : M.obj) (k : N M) :
    budget M (unpack (token M O)) k ↔ budget M O k := by
  simp only [budget,coded_seen]

end IU881.Freeze
