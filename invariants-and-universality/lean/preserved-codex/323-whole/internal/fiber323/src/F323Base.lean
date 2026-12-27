import CE321AD
import IU323Exact
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


theorem fin (s : Small M a) : IU323.FiniteIn M a := by
  obtain ⟨L,n,h⟩ := s.cover
  exact ⟨n,L,h⟩

theorem numSub (m : N M) : M.sub m.v M.omega := (M.power_spec _ _).mp (IU323.numC m)

theorem finite (s : IU323.FiniteIn M a) : Small M a := by
  obtain ⟨m,L,h⟩ := s
  have d : V (base M) (read M L) := by qo
  apply ((nsmall m).image d).down
  intro x hx
  obtain ⟨i,hi,rfl⟩ := h _ hx
  exact (mem_img _ d _).mpr ⟨i.v,hi,rfl⟩

theorem cnt (s : Small M a) : IU323.Count M a := by
  obtain ⟨L,_,h⟩ := s.cover
  refine ⟨L,fun x hx => ?_⟩
  obtain ⟨i,_,hi⟩ := h _ hx
  exact ⟨i,hi⟩

theorem listed : Listed M a ↔ IU323.Small M a := by
  constructor
  · rintro ⟨h,L,l⟩
    exact ⟨h,L,fun x hx => ((l x).mp hx).2⟩
  rintro ⟨h,L,l⟩
  let p := fun z => if M.mem (read M L z) a then read M L z else M.pair M.omega M.omega
  have d : V (base M) p := by unfold p; qo
  refine ⟨h,graph M M.omega p,fun x => ⟨fun hx => ⟨(M.power_spec _ _).mp (h _ hx),?_⟩,?_⟩⟩
  · obtain ⟨i,rfl⟩ := l _ hx
    exact ⟨i,(read_graph d i.ok).trans (ite_eq_left hx)⟩
  rintro ⟨hx,i,rfl⟩
  rw [read_graph d i.ok] at hx ⊢
  unfold p at hx ⊢
  split at hx <;> rename_i he
  · rw [ite_eq_left he]; exact he
  · exact (real_blank M hx).elim

theorem toX : M.mem a (IU323.X M) ↔ Listed M a ∧ Endless M a := by
  rw [IU323.memX,listed]
  exact ⟨fun h => ⟨h.1,IU323.stream h.1.2 h.2⟩,fun ⟨h,t,r,j⟩ => ⟨h,fun f => IU323.noStream f t r j⟩⟩

def rows (M : Model.{u}) (n w : M.obj) := img M n (read M w)
def supp (M : Model.{u}) (n w : M.obj) := M.sUnion (rows M n w)

theorem memRows : M.mem a (rows M n w) ↔ ∃ i, M.mem i n ∧ a = read M w i :=
  mem_img _ (f:=read M w) (by qo) _

theorem inSupp : M.mem a (supp M n w) ↔ ∃ i, M.mem i n ∧ M.mem a (read M w i) := by
  unfold supp; rw [M.union_spec]
  constructor
  · rintro ⟨r,h,t⟩
    obtain ⟨i,hi,rfl⟩ := memRows.mp h
    exact ⟨i,hi,t⟩
  · rintro ⟨i,h,t⟩
    exact ⟨_,memRows.mpr ⟨i,h,rfl⟩,t⟩

theorem occupied : M.mem a (supp M n w) ↔ col M n w a ≠ M.empty := by
  rw [inSupp]
  constructor
  · rintro ⟨i,hi,h⟩ e
    exact M.empty_spec i (e ▸ (mem_col _ _ _ _).mpr ⟨hi,h⟩)
  · intro h
    by_contra k
    apply h; apply M.ext; intro i
    exact iff_of_false (fun t => k ⟨i,(mem_col _ _ _ _).mp t⟩) (M.empty_spec i)

theorem support (s : Small M n) (p : Tuple M n w) : IU323.Small M (supp M n w) := by
  apply inductionSet (p:=fun b => IU323.Small M (supp M b w)) _ s _ _
  · unfold IU323.Small IU323.Count IU323.C supp rows; qo
  · have d : M.sub (supp M M.empty w) M.empty := by
      intro x hx
      obtain ⟨i,h,_⟩ := inSupp.mp hx
      exact (M.empty_spec i h).elim
    exact ⟨subtrans d (emsub _),(cnt (small_empty M)).sub d⟩
  intro b i _ hi ih
  have h := ih.un (listed.mp (p.2 i hi))
  have d : M.sub (supp M (add M b i) w) (un M (supp M b w) (read M w i)) := by
    intro x hx
    obtain ⟨j,hj,hxx⟩ := inSupp.mp hx
    rcases (mem_add _ _ _).mp hj with k|rfl
    · exact (mem_un _ _ _).mpr (.inl (inSupp.mpr ⟨_,k,hxx⟩))
    · exact (mem_un _ _ _).mpr (.inr hxx)
  exact ⟨subtrans d h.1,h.2.sub d⟩

theorem graphs {p : M.obj → M.obj} (d : V (base M) p) :
    M.mem x (graph M n p) ↔ ∃ i, M.mem i n ∧ x = M.ordered i (p i) :=
  mem_img _ ((V.root M).ord d) _

theorem canonical (p : w = graph M n (read M w)) (q : v = graph M n (read M v))
    (h : ∀ i, M.mem i n → read M w i = read M v i) : w = v :=
  p.trans ((graph_congr _ (by qo) (by qo) h).trans q.symm)

def repr (M : Model.{u}) (o : Bool) (n w : M.obj) := if o then w else rows M n w
def Valid (M : Model.{u}) (n w : M.obj) := Tuple M n w ∧ Distinct M n w

theorem dr (o : Bool) (p : V A f) (q : V A g) :
    V A (fun x => repr M o (f x) (g x)) := by
  cases o <;> simp only [repr, Bool.false_eq_true, ↓reduceIte, rows] <;> qo

theorem dv (p : V A f) (q : V A g) : D A (fun x => Valid M (f x) (g x)) := by
  unfold Valid Distinct; so

theorem matching {o : Bool} (h : repr M o n w = repr M o n v)
    (hi : M.mem i n) : ∃ j, M.mem j n ∧ read M w i = read M v j := by
  cases o
  · change rows M n w = rows M n v at h
    exact memRows.mp (h ▸ (show M.mem (read M w i) (rows M n w) from memRows.mpr ⟨i,hi,rfl⟩))
  · change w = v at h
    exact ⟨i,hi,by rw [h]⟩

end Fiber323
