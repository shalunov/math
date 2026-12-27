import F323Lower
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


theorem emptySmall (h : ∀ x, ¬ M.mem x a) : Small M a :=
  (small_empty M).down fun _ hx => (h _ hx).elim

/-- Finite union using only internal separation, without a choice of bounds. -/
theorem cover {H : M.obj → M.obj → Prop}
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {l r : Δ → M.obj}, V B l → V B r →
      D B (fun x => H (l x) (r x)))
    (s : Small M n) (h : ∀ x, M.mem x a → ∃ i, M.mem i n ∧ H i x)
    (b : ∀ i, M.mem i n → Small M (cut M a (H i))) : Small M a := by
  let L := fun v => cut M a fun x => ∃ i, M.mem i v ∧ H i x
  have memL (v x : M.obj) : M.mem x (L v) ↔ M.mem x a ∧ ∃ i, M.mem i v ∧ H i x := by
    unfold L; apply mem_cut; repeat' first | qstep | with_reducible apply d
  have eq : L n = a := M.ext _ _ fun x => (memL _ _).trans
    ⟨And.left,fun hx => ⟨hx,h x hx⟩⟩
  rw [← eq]
  apply inductionSet (p:=fun z => Small M (L z)) _ s _ _
  · unfold L; repeat' first | qstep | with_reducible apply d
  · apply emptySmall; intro x hx
    obtain ⟨_,i,hi,_⟩ := (memL _ _).mp hx
    exact M.empty_spec i hi
  intro v i _ hi ih
  apply (ih.union (b _ hi)).down; intro x hx
  obtain ⟨hx',j,hj,g⟩ := (memL _ _).mp hx
  rw [mem_un]
  rcases (mem_add _ _ _).mp hj with k|rfl
  · exact .inl ((memL _ _).mpr ⟨hx',_,k,g⟩)
  · exact .inr ((mem_cut _ (p:=H j) (d (V.const _) (V.root M)) _).mpr ⟨hx',g⟩)

def exc (M : Model.{u}) (n w K : M.obj) :=
  cut M (IU323.C M) fun x => ∃ B, M.atPair K (col M n w x) B ∧ col M n w x ≠ B

theorem excAt : M.mem x (exc M n w R) ↔
    M.mem x (IU323.C M) ∧ ∃ B, M.atPair R (col M n w x) B ∧ col M n w x ≠ B := by
  unfold exc; apply mem_cut; so

def Rigid (M : Model.{u}) (n w R : M.obj) :=
  ∀ b B, M.atPair R b B → b ≠ B → Small M (cell M n w b)

theorem excSmall {m : N M} (r : Rigid M m.v w R) : Small M (exc M m.v w R) := by
  apply cover (H:=fun i x => col M m.v w x = i) (by intros; so) (actual m w).small
  · intro x hx
    exact ⟨_,(in_shape _ _).2.2.2 _ ((M.power_spec _ _).mp (excAt.mp hx).1),rfl⟩
  intro i _
  let L := cut M (exc M m.v w R) fun x => col M m.v w x = i
  have memL (x : M.obj) : M.mem x L ↔ M.mem x (exc M m.v w R) ∧ col M m.v w x = i :=
    mem_cut _ (p:=fun x => col M m.v w x = i) (by so) _
  by_cases g : ∃ x, M.mem x L
  · obtain ⟨x,hx⟩ := g
    obtain ⟨t,rfl⟩ := (memL x).mp hx
    obtain ⟨_,B,h,e⟩ := excAt.mp t
    apply (r _ _ h e).down; intro y hy
    obtain ⟨u,k⟩ := (memL _).mp hy
    exact cellAt.mpr ⟨(excAt.mp u).1,k⟩
  exact emptySmall fun x hx => g ⟨x,hx⟩

/-- The possible modifications are bounded by the power set of n × E. -/
def rebuild (M : Model.{u}) (n w E d : M.obj) :=
  graph M n fun i => un M (cut M (read M w i) fun x => ¬ M.mem x E)
    (cut M E fun x => M.atPair d i x)

theorem drebuild (n w E : M.obj) : V (base M) (rebuild M n w E) := by
  unfold rebuild; qo

theorem fit {E : M.obj} (p : Tuple M n w) (q : Tuple M n v)
    (h : ∀ x, M.sub x M.omega → ¬ M.mem x E → col M n w x = col M n v x) :
    M.mem v (img M (M.power (prod M n E)) (rebuild M n w E)) := by
  let d := cut M (prod M n E) fun z => ∃ i x, z = M.ordered i x ∧ M.mem x (read M v i)
  have dm (z : M.obj) : M.mem z d ↔ M.mem z (prod M n E) ∧
      ∃ i x, z = M.ordered i x ∧ M.mem x (read M v i) := by
    unfold d; apply mem_cut; qo
  apply (mem_img _ (drebuild _ _ _) _).mpr
  refine ⟨d,(M.power_spec _ _).mpr fun _ hz => ((dm _).mp hz).1,?_⟩
  apply q.1.trans; unfold rebuild; apply graph_congr _ (by qo) (by qo)
  intro i hi; apply M.ext; intro x
  rw [mem_un,mem_cut _ (by qo),mem_cut _ (by qo)]
  constructor
  · intro hx
    by_cases he : M.mem x E
    · exact .inr ⟨he,(dm _).mpr ⟨(at_prod _ _ _ _).mpr ⟨hi,he⟩,_,_,rfl,hx⟩⟩
    have u := h x ((M.power_spec _ _).mp ((q.2 _ hi).1 _ hx)) he
    exact .inl ⟨((mem_col _ _ _ _).mp (u.symm ▸ (mem_col _ _ _ _).mpr ⟨hi,hx⟩)).2,he⟩
  rintro (⟨hx,he⟩|⟨_,hd⟩)
  · have u := h x ((M.power_spec _ _).mp ((p.2 _ hi).1 _ hx)) he
    exact ((mem_col _ _ _ _).mp (u ▸ (mem_col _ _ _ _).mpr ⟨hi,hx⟩)).2
  obtain ⟨_,j,y,f,t⟩ := (dm _).mp hd
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) f
  exact t

end Fiber323
