import CEShape
import CEAccepted
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def fst (M : Model.{u}) (u : M.obj) := pick M.empty fun x => ∃ y, u = M.ordered x y
def snd (M : Model.{u}) (u : M.obj) := pick M.empty fun y => ∃ x, u = M.ordered x y
theorem fstDef (M : Model.{u}) : Definable M (fst M) := by
  intro Γ A f h; unfold fst; apply V.pick <;> so
theorem sndDef (M : Model.{u}) : Definable M (snd M) := by
  intro Γ A f h; unfold snd; apply V.pick <;> so
@[simp] theorem fst_ord (x y : M.obj) : fst M (M.ordered x y) = x :=
  pick_spec (p:=fun a => ∃ b, M.ordered x y = M.ordered a b)
    ⟨y,rfl⟩ fun _ ⟨_,e⟩ => (op_inj (M:=M) e).1.symm
@[simp] theorem snd_ord (x y : M.obj) : snd M (M.ordered x y) = y :=
  pick_spec (p:=fun b => ∃ a, M.ordered x y = M.ordered a b)
    ⟨x,rfl⟩ fun _ ⟨_,e⟩ => (op_inj (M:=M) e).2.symm

def Full (M : Model.{u}) (n w : M.obj) :=
  Tuple M n w ∧ ∀ i, M.mem i n → Endless M (read M w i)
structure Panel (M : Model.{u}) (n B L : M.obj) (p : M.obj → M.obj) (w : M.obj) : Prop where
  full : Full M n w
  on : ∀ x z, Supply M B L x z → col M n w z = p x
  off : ∀ z, (¬ ∃ x, Supply M B L x z) → col M n w z = M.empty

variable {B L n m w v r s t : M.obj} {p q : M.obj → M.obj}
theorem panel (d : Definable M p)
    (cov : ∀ x, M.mem x B → ∃ i : N M, read M L i.v = x)
    (sub : ∀ x, M.mem x B → M.sub (p x) n)
    (top : ∃ x, M.mem x B ∧ p x = n) : ∃ w, Panel M n B L p w := by
  have e : V (base M) (row M B L p) := drow d (V.const _) (V.const _) (V.root _)
  let w := graph M n (row M B L p)
  have wr (i) (hi : M.mem i n) : read M w i = row M B L p i := read_graph e hi
  refine ⟨w,⟨⟨graph_canon _ e,?_⟩,?_⟩,?_,?_⟩
  · intro i hi; rw [wr _ hi]; exact row_listed d _ _ _
  · intro i hi
    obtain ⟨x,hx,h⟩ := top
    obtain ⟨j,rfl⟩ := cov _ hx
    rw [wr _ hi]
    apply row_endless d hx
    rwa [h]
  · intro x z hx
    apply M.ext; intro i; rw [mem_col]
    constructor
    · rintro ⟨hi,k⟩; rw [wr _ hi] at k
      obtain ⟨u,hu,j⟩ := (mem_row d _ _ _ _).mp k
      rwa [disjoint hx hu]
    · intro h
      have hi := sub _ hx.1 i h
      rw [wr _ hi]; exact ⟨hi,(mem_row d _ _ _ _).mpr ⟨x,hx,h⟩⟩
  · intro z hz
    apply M.ext; intro i; rw [mem_col]
    refine ⟨fun ⟨hi,h⟩ => ?_,fun h => (M.empty_spec _ h).elim⟩
    rw [wr _ hi] at h
    obtain ⟨x,hx,_⟩ := (mem_row d _ _ _ _).mp h
    exact (hz ⟨_,hx⟩).elim

variable {X Y Z : Form M}
theorem panels_exact (a : Panel M X.n.v B L p w) (b : Panel M Y.n.v B L q v)
    (cov : ∀ x, M.mem x B → ∃ i : N M, read M L i.v = x)
    (e : Link X Y r)
    (inc : ∀ x, M.mem x B → M.atPair r (p x) (q x))
    (onto : ∀ x y, M.atPair r x y → ∃ u, M.mem u B ∧ p u = x ∧ q u = y) :
    joint M X.n.v Y.n.v w v = r ∧ shape M X.n.v w = X.car ∧ shape M Y.n.v v = Y.car := by
  apply e.exactShape
  · intro z _
    by_cases h : ∃ u, Supply M B L u z
    · obtain ⟨u,h⟩ := h
      rw [a.on _ _ h,b.on _ _ h]; exact inc _ h.1
    · rw [a.off z h,b.off z h]; exact e.bot
  · intro x y h
    obtain ⟨u,hu,rfl,rfl⟩ := onto x y h
    obtain ⟨i,hi⟩ := cov u hu
    have k : Supply M B L u (singletonReal (cp i 0)) := ⟨hu,i,0,hi,rfl⟩
    exact ⟨_,single_real _,a.on _ _ k,b.on _ _ k⟩

def Presents (X : Form M) (w : M.obj) := Tuple M X.n.v w ∧ shape M X.n.v w = X.car
theorem realize3 (a : Link X Y r) (b : Link Y Z s) (c : Link X Z t) (d : Triangle M r s t) :
    ∃ u v w, Presents X u ∧ Presents Y v ∧ Presents Z w ∧
      joint M X.n.v Y.n.v u v = r ∧ joint M Y.n.v Z.n.v v w = s ∧
      joint M X.n.v Z.n.v u w = t ∧ Full M X.n.v u ∧ Full M Y.n.v v ∧ Full M Z.n.v w := by
  let P := fun z => fst M (fst M z)
  let Q := fun z => snd M (fst M z)
  let R := snd M
  let key := fun x y z => M.ordered (M.ordered x y) z
  have p : Definable M P := fun e => fstDef M (fstDef M e)
  have q : Definable M Q := fun e => sndDef M (fstDef M e)
  have k : Definable M R := sndDef M
  let H := fun x => M.atPair r (P x) (Q x) ∧ M.atPair s (Q x) (R x) ∧ M.atPair t (P x) (R x)
  have dh : D (base M) H := by
    have l := p (V.root M); have m := q (V.root M); have j := k (V.root M)
    exact (dat (V.const r) l m).and ((dat (V.const s) m j).and (dat (V.const t) l j))
  obtain ⟨B,hB⟩ := sep (prod M (prod M X.car Y.car) Z.car) dh
  have finite : Small M B := ((X.small.product Y.small).product Z.small).down
    (fun _ h => ((hB _).mp h).1)
  obtain ⟨L,_,e⟩ := finite.cover
  have cov (x) (hx : M.mem x B) : ∃ i : N M, read M L i.v = x := by
    obtain ⟨i,_,u⟩ := e x hx; exact ⟨i,u⟩
  have ins (x y z) (l : M.atPair r x y) (m : M.atPair s y z) (n : M.atPair t x z) :
      M.mem (key x y z) B := by
    refine (hB _).mpr ⟨(at_prod _ _ _ _).mpr ⟨a.typed _ l,(b.at m).2⟩,?_⟩
    simp only [H,key,P,Q,R,fst_ord,snd_ord]; exact ⟨l,m,n⟩
  have full := ins _ _ _ a.top b.top c.top
  have onB (x) (hx : M.mem x B) := ((hB x).mp hx).2
  obtain ⟨u,hu⟩ := panel (n:=X.n.v) p cov
    (fun x hx => (M.power_spec _ _).mp (X.bounds _ (a.at (onB x hx).1).1))
    ⟨_,full,by simp only [P,key,fst_ord]⟩
  obtain ⟨v,hv⟩ := panel (n:=Y.n.v) q cov
    (fun x hx => (M.power_spec _ _).mp (Y.bounds _ (a.at (onB x hx).1).2))
    ⟨_,full,by simp only [Q,key,fst_ord,snd_ord]⟩
  obtain ⟨w,hw⟩ := panel (n:=Z.n.v) k cov
    (fun x hx => (M.power_spec _ _).mp (Z.bounds _ (b.at (onB x hx).2.1).2))
    ⟨_,full,by simp only [R,key,snd_ord]⟩
  have ab := panels_exact hu hv cov a (fun x hx => (onB x hx).1) (by
    intro x y h; obtain ⟨z,i,j⟩ := d.ab x y h
    exact ⟨_,ins _ _ _ h i j,by simp [P,key],by simp [Q,key]⟩)
  have bc := panels_exact hv hw cov b (fun x hx => (onB x hx).2.1) (by
    intro y z h; obtain ⟨x,i,j⟩ := d.bc y z h
    exact ⟨_,ins _ _ _ i h j,by simp [Q,key],by simp [R,key]⟩)
  have ac := panels_exact hu hw cov c (fun x hx => (onB x hx).2.2) (by
    intro x z h; obtain ⟨y,i,j⟩ := d.ac x z h
    exact ⟨_,ins _ _ _ i j h,by simp [P,key],by simp [R,key]⟩)
  exact ⟨u,v,w,⟨hu.full.1,ab.2.1⟩,⟨hv.full.1,ab.2.2⟩,⟨hw.full.1,bc.2.2⟩,
    ab.1,bc.1,ac.1,hu.full,hv.full,hw.full⟩

theorem realize2 (a : Link X Y r) :
    ∃ u v, Presents X u ∧ Presents Y v ∧ joint M X.n.v Y.n.v u v = r := by
  obtain ⟨u,v,_,e,f,_,h,_⟩ := realize3 a (diag_link Y) (a.comp (diag_link Y))
    (a.triangle (diag_link Y))
  exact ⟨u,v,e,f,h⟩

end CE321
