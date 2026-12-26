import IU632ArityFinite
import IU632Labels

/-! Lexicographic sorting of an internally finite family of slot tables.
Induction uses the model's natural numbers, including nonstandard lengths. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {n m : N M} {K A B t : M.obj}
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

def Sorted (n m : N M) (S f : M.obj) :=
  graph M.mem f (fun i => M.mem i m.v) (fun t => M.mem t S) ∧
  (∀ t, M.mem t S → ∃! i, M.mem i m.v ∧ app M.mem f i t) ∧
  ∀ i j, M.mem i m.v → M.mem j m.v → M.mem i j → Before M n (read M f i) (read M f j)

private theorem before_asymm {x y : M.obj} (a : Before M n x y) (b : Before M n y x) :
    False := by
  obtain ⟨i,hi,e,h⟩ := a
  obtain ⟨j,hj,d,g⟩ := b
  rcases (nat_ordinal n).2.2 i j hi hj with rfl|u|u
  · exact no_cycle e d
  · rw [g i u] at e
    exact mem_irrefl M _ e
  · rw [h j u] at d
    exact mem_irrefl M _ d

/-- Delete the chosen value and move the last value into the vacated
place if it was not last. -/
private theorem delete (e : Equinumerous M (S m).v A) (ht : M.mem t A)
    (hb : ∀ x, M.mem x B ↔ M.mem x A ∧ x ≠ t) : Equinumerous M m.v B := by
  obtain ⟨f,h,inj,onto⟩ := e.reads
  let z := read M f m.v
  let F := fun i => if read M f i = t then z else read M f i
  have d : V (base M) F := V.ite (((V.const f).rd (V.root M)).eq (V.const t))
    (V.const z) ((V.const f).rd (V.root M))
  have old i (hi : M.mem i m.v) : M.mem i (S m).v := (mem_succ M _ _).mpr (.inl hi)
  have ne i (hi : M.mem i m.v) : read M f i ≠ z :=
    fun k => mem_irrefl M _ ((inj _ _ (old _ hi) (next m) k) ▸ hi)
  apply Equinumerous.of_definable d
  · intro i hi
    apply (hb _).mpr
    unfold F
    split
    next r => exact ⟨h _ (next m),fun k => ne i hi (r.trans k.symm)⟩
    next r => exact ⟨h _ (old _ hi),r⟩
  · intro i j hi hj eq
    apply inj _ _ (old _ hi) (old _ hj)
    unfold F at eq
    split at eq <;> rename_i u <;> split at eq <;> rename_i v
    · exact u.trans v.symm
    · exact (ne j hj eq.symm).elim
    · exact (ne i hi eq).elim
    · exact eq
  · intro x hx
    obtain ⟨hx',xt⟩ := (hb x).mp hx
    obtain ⟨i,hi,rfl⟩ := onto x hx'
    rcases (mem_succ M m.v i).mp hi with a|rfl
    · exact ⟨i,a,ite_eq_right xt⟩
    obtain ⟨j,hj,r⟩ := onto t ht
    rcases (mem_succ M m.v j).mp hj with b|rfl
    · exact ⟨j,b,ite_eq_left r⟩
    exact (xt r).elim

private theorem prepend {f : M.obj} (ht : M.mem t A)
    (hb : ∀ x, M.mem x B ↔ M.mem x A ∧ x ≠ t)
    (first : ∀ x, M.mem x B → Before M n t x) (hf : Sorted n m B f) :
    ∃ g, Sorted n (S m) A g := by
  let F := fun i => if i = M.empty then t else read M f (pred (asN M i)).v
  have d : V (base M) F := V.ite ((V.root M).eq (V.const _)) (V.const _)
    ((V.const f).rd (Num.norm (V.root M)).pred.v)
  have zero : F M.empty = t := ite_eq_left rfl
  have succ (j : N M) : F (S j).v = read M f j.v := by
    have ne : (S j).v ≠ M.empty := fun h => sn j (N.ext h)
    unfold F
    rw [ite_eq_right ne,asN_v,pred_s]
  have cases (i) (hi : M.mem i (S m).v) : i = M.empty ∨ ∃ j : N M, j < m ∧ i = (S j).v := by
    let x : N M := ⟨i,nat_sub_omega (S m) _ hi⟩
    have hx : x < S m := hi
    change x.v = M.empty ∨ ∃ j : N M, j < m ∧ x.v = (S j).v
    rcases casesN x with a|⟨j,a⟩
    · rw [a]; exact .inl rfl
    · rw [a] at hx ⊢
      exact .inr ⟨j,ss.mp hx,rfl⟩
  have tail (j : N M) (hj : j < m) : M.mem (read M f j.v) B := (Slot.entry hf.1 hj).1
  have mem (i) (hi : M.mem i (S m).v) : M.mem (F i) A := by
    rcases cases i hi with rfl|⟨j,hj,rfl⟩
    · rwa [zero]
    rw [succ]
    exact ((hb _).mp (tail _ hj)).1
  obtain ⟨g,hg,w⟩ := graph_exists_on (M:=M) (S m).v (B:=fun x => M.mem x A) d mem
  have val (i) (hi : M.mem i (S m).v) : read M g i = F i := read_spec hg (w _ hi)
  have inc (i j) (hi : M.mem i (S m).v) (hj : M.mem j (S m).v) (l : M.mem i j) :
      Before M n (read M g i) (read M g j) := by
    rw [val i hi,val j hj]
    rcases cases j hj with rfl|⟨q,hq,rfl⟩
    · exact (M.empty_spec _ l).elim
    rw [succ]
    rcases cases i hi with rfl|⟨p,hp,rfl⟩
    · rw [zero]
      exact first _ (tail _ hq)
    rw [succ]
    exact hf.2.2 _ _ hp hq ((ss (a:=p) (b:=q)).mp l)
  have image (x) (hx : M.mem x A) : ∃ i, M.mem i (S m).v ∧ app M.mem g i x := by
    by_cases e : x = t
    · rw [e,← zero]
      exact ⟨_,ltS.mpr (zle m),w _ (ltS.mpr (zle m))⟩
    obtain ⟨i,⟨hi,ap⟩,_⟩ := hf.2.1 x ((hb _).mpr ⟨hx,e⟩)
    let j : N M := ⟨i,nat_sub_omega m _ hi⟩
    have h : S j < S m := ss.mpr hi
    have eq : F (S j).v = x := (succ j).trans (read_spec hf.1 ap)
    exact ⟨_,h,eq ▸ w _ h⟩
  refine ⟨g,hg,?_,inc⟩
  intro x hx
  obtain ⟨i,hi,appx⟩ := image x hx
  refine ⟨i,⟨hi,appx⟩,?_⟩
  rintro j ⟨hj,appy⟩
  have eq := (read_spec hg appx).trans (read_spec hg appy).symm
  rcases (nat_ordinal (S m)).2.2 j i hj hi with e|a|a
  · exact e
  · have k := inc j i hj hi a
    rw [eq] at k
    exact (before_asymm k k).elim
  · have k := inc i j hi hj a
    rw [eq] at k
    exact (before_asymm k k).elim

theorem sorted_exists {S : M.obj} (hk : M.Ordinal K)
    (hs : ∀ t, M.mem t S → Slot M n K t) (e : Equinumerous M m.v S) :
    ∃ f, Sorted n m S f := by
  apply D.ind (r:=fun l => ∀ A, (∀ t, M.mem t A → Slot M n K t) →
    Equinumerous M l.v A → ∃ f, Sorted n l A f) _ _ _ m S hs e
  · unfold Sorted Slot Equinumerous graph ExistsUnique Before
    simp only [op_iff,app_iff]
    fo
  · rintro _ _ ⟨f,h,u⟩
    exact ⟨f,h,u,fun i _ hi => (M.empty_spec i hi).elim⟩
  intro l ih A ha ea
  obtain ⟨_,mem,_,_⟩ := ea.reads
  obtain ⟨z,hz,min⟩ := slot_min hk ha ⟨_,mem _ (next l)⟩
  obtain ⟨B,hb⟩ := sep (M:=M) A (p:=fun x => x ≠ z) (by fo)
  obtain ⟨f,hf⟩ := ih B (fun x hx => ha x ((hb x).mp hx).1) (delete ea hz hb)
  apply prepend hz hb _ hf
  intro x hx
  obtain ⟨hx',ne⟩ := (hb x).mp hx
  exact ((slot_linear hk (ha z hz) (ha x hx')).resolve_left ne.symm).resolve_right (min x hx')

theorem sorted_unique {S : M.obj} (hk : M.Ordinal K)
    (hs : ∀ t, M.mem t S → Slot M n K t) {f g : M.obj}
    (a : Sorted n m S f) (b : Sorted n m S g) {i : M.obj} (hi : M.mem i m.v) :
    read M f i = read M g i := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨D,hD⟩ := sep (M:=M) m.v (p:=fun j => read M f j ≠ read M g j) (by fo)
  obtain ⟨j,hj,hmin⟩ := M.foundation D (fun e => M.empty_spec _ (e ▸ (hD i).mpr ⟨hi,ne⟩))
  obtain ⟨jm,diff⟩ := (hD _).mp hj
  have agree (p) (hp : M.mem p j) : read M f p = read M g p :=
    Classical.byContradiction fun h => hmin p hp
      ((hD p).mpr ⟨(nat_ordinal m).1 _ jm _ hp,h⟩)
  have later {f g} (a : Sorted n m S f) (b : Sorted n m S g)
      (d : read M f j ≠ read M g j)
      (u : ∀ p, M.mem p j → read M f p = read M g p) :
      Before M n (read M g j) (read M f j) := by
    obtain ⟨p,⟨hp,app⟩,_⟩ := b.2.1 _ (Slot.entry a.1 jm).1
    have eq := read_spec b.1 app
    rcases (nat_ordinal m).2.2 p j hp jm with rfl|l|l
    · exact (d eq.symm).elim
    · have t := a.2.2 _ _ hp jm l
      rw [u p l,eq] at t
      exact (before_asymm t t).elim
    · rw [← eq]
      exact b.2.2 _ _ jm hp l
  have fslot := hs _ (Slot.entry a.1 jm).1
  have gslot := hs _ (Slot.entry b.1 jm).1
  rcases slot_linear hk fslot gslot with eq|l|l
  · exact diff eq
  · exact before_asymm l (later a b diff agree)
  · exact before_asymm l (later b a diff.symm (fun p u => (agree p u).symm))

end
end InvariantsUniversality.Chapter6.InternalJ
