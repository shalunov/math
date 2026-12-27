import IU631AReverse
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000



theorem blockGraph (p : (model M).partition M.omega K P) :
    ∃ g, ∀ x y, M.mem x K → M.mem y K → IU631FO.block M g x = IU631FO.block M g y →
      ∀ I, M.mem I P → M.mem x I → M.mem y I := by
  obtain ⟨e,h⟩ := p.1
  let r x := pick M.empty (fun i => M.mem i P ∧ M.mem x i)
  have d : V (base M) r := by unfold r; apply V.pick (V.const _); fo
  have v (x) (hx : M.mem x K) : M.mem (r x) P ∧ M.mem x (r x) := by
    obtain ⟨i,a,b,c⟩ := p.2.2 x hx
    have t : r x = i := pick_spec (p:=fun i => M.mem i P ∧ M.mem x i) ⟨a,b⟩
      (fun _ l => c _ l.1 l.2)
    rw [t]; exact ⟨a,b⟩
  obtain ⟨g,hg,k⟩ := graph_exists_on K (B:=fun i => M.mem i M.omega)
    ((V.const e).rd d) (fun x hx => (read_mem (M:=M) h.1 (v x hx).1).1)
  have eq (x) (hx : M.mem x K) : (IU631FO.block M g x).v = read M e (r x) := by
    let n : N M := ⟨read M g x,(atG hg hx).1⟩
    change (asN M n.v).v = _
    rw [asN_v]; exact read_spec hg (k _ hx)
  refine ⟨g,?_⟩
  intro x y hx hy same I hi u
  have ed := (eq x hx).symm.trans ((congrArg N.v same).trans (eq y hy))
  have a := (read_mem (M:=M) h.1 (v x hx).1).2
  rw [ed] at a
  have w := h.2 _ _ _ a (read_mem (M:=M) h.1 (v y hy).1).2
  obtain ⟨j,_,_,l⟩ := p.2.2 _ hx
  rw [l _ hi u,← l _ (v x hx).1 (v x hx).2,w]
  exact (v y hy).2

def good (M : Model.{u}) (B g a : M.obj) :=
  ∃ x y, M.mem x B ∧ M.mem y B ∧ a ≠ x ∧ a ≠ y ∧ x ≠ y ∧
    IU631FO.block M g a = IU631FO.block M g x ∧ IU631FO.block M g a = IU631FO.block M g y

def earlier (M : Model.{u}) (B g a : M.obj) :=
  ∃ x, M.mem x B ∧ M.mem x a ∧ IU631FO.block M g a = IU631FO.block M g x

def key (M : Model.{u}) (B g a : M.obj) :=
  cp (IU631FO.block M g a) (if earlier M B g a then 1 else 0)

theorem keyV (B g : M.obj) : Num (base M) (key M B g) := by
  unfold key earlier IU631FO.block
  apply Num.cp
  · fo
  · apply Num.cond _ (Num.const _) (Num.const _); fo

theorem lost (a : Arithmetic M K) (s : M.sub B K) (hx : M.mem x B)
    (hy : M.mem y B) (nx : ¬good M B g x) (ny : ¬good M B g y)
    (h : key M B g x = key M B g y) : x = y := by
  have bad {x y} (hx : M.mem x B) (hy : M.mem y B) (ny : ¬good M B g y)
      (l : M.mem x y) (e : key M B g x = key M B g y) : False := by
    obtain ⟨w,u⟩ := cp_inj e
    have b : earlier M B g y := ⟨_,hx,l,w.symm⟩
    rw [ite_eq_left b] at u
    have t : earlier M B g x := by
      apply Classical.byContradiction; intro no
      rw [ite_eq_right no] at u
      exact nz u.symm
    obtain ⟨z,hz,m,k⟩ := t
    exact ny ⟨x,z,hx,hz,fun e => mem_irrefl M _ (e ▸ l),
      fun e => (model M).asym _ _ l (e.symm ▸ m),
      fun e => mem_irrefl M _ (e ▸ m),w.symm,w.symm.trans k⟩
  rcases chain a (s _ hx) (s _ hy) with e|e|e
  · exact e
  · exact (bad hx hy ny e h).elim
  · exact (bad hy hx nx e h.symm).elim

theorem keep (a : Arithmetic M K) (g : M.obj) (h : full M.mem B K) :
    ∃ T, full M.mem T K ∧ ∀ x, M.mem x T → M.mem x B ∧ good M B g x := by
  obtain ⟨T,e⟩ := sep (M:=M) B (p:=good M B g) (by unfold good IU631FO.block; fo)
  have neg {x} (b : M.mem x B) (k : ¬M.mem x T) : ¬good M B g x :=
    fun u => k ((e x).mpr ⟨b,u⟩)
  have intoB : into M K B := by
    obtain ⟨_,f,hf,_⟩ := to33 h
    exact ⟨f,hf⟩
  obtain ⟨x,hx⟩ : ∃ x, M.mem x T := by
    apply Classical.byContradiction
    intro no
    obtain ⟨f,ef,_⟩ := formEmb (X:=B) (Y:=M.omega) (keyV B g).v
      (fun _ _ => (key _ _ _ _).ok)
      (fun x y b c eq => lost a h.1 b c (neg b (fun u => no ⟨x,u⟩))
        (neg c (fun u => no ⟨y,u⟩)) (N.ext eq))
    exact (a.initial ⟨_,a.infinite,compose intoB ⟨f,ef⟩⟩).elim
  let F := fun y => if M.mem y T then M.ordered M.empty y else
    M.ordered (S (key M B g y)).v x
  have d : V (base M) F := V.ite ((V.root M).mem (V.const _))
    ((V.const _).ord (V.root M)) ((keyV B g).s.v.ord (V.const _))
  have b (y) (_ : M.mem y B) : M.mem (F y) (cart M M.omega T) := by
    apply (cart_spec (M:=M) _ _ _).mpr
    unfold F
    split
    · exact ⟨_,_,rfl,M.infinity.1.1,by assumption⟩
    · exact ⟨_,_,rfl,(S _).ok,hx⟩
  have i (y z) (hy : M.mem y B) (hz : M.mem z B) (l : F y = F z) : y = z := by
    unfold F at l
    split at l <;> split at l
    · exact (op_inj (M:=M) l).2
    · exact (sn _ (N.ext (op_inj (M:=M) l).1.symm)).elim
    · exact (sn _ (N.ext (op_inj (M:=M) l).1)).elim
    · exact lost a h.1 hy hz (neg hy (by assumption)) (neg hz (by assumption))
        (injS (N.ext (op_inj (M:=M) l).1))
  obtain ⟨f,ef,_⟩ := formEmb d b i
  refine ⟨T,from33 (union_full (X:=M.omega) a (fun _ t => h.1 _ ((e _).mp t).1)
    (incl (fun _ k => k)) (compose intoB ⟨f,ef⟩)),fun _ k => (e _).mp k⟩

end IU631Arbitrary
