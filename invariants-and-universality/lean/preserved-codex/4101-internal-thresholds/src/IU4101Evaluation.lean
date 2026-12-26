import IU4101Threshold
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Node (B E L x t n : V) :=
  (¬ ∃ j, val L n j ∧ row B j x) ∧ (¬ ∃ j, val E n j ∧ j ∈ t)
def Piece (w B E L x D t : V) := sub D w ∧
  ∀ n, n ∈ D → (∀ j, val E n j → j ∈ D) ∧ (n ∈ t ↔ Node B E L x t n)

def nodeF (B E L x t n : Nat) :=
  both (.imp (ex (both (valF (L+1) (n+1) 0) (rowF (B+1) 0 (x+1)))) .bot)
    (.imp (ex (both (valF (E+1) (n+1) 0) (.mem 0 (t+1)))) .bot)
def pieceF (w B E L x D t : Nat) :=
  both (subF D w) (.all (.imp (.mem 0 (D+1))
    (both (.all (.imp (valF (E+2) 1 0) (.mem 0 (D+2))))
      (iffF (.mem 0 (t+1)) (nodeF (B+1) (E+1) (L+1) (x+1) (t+1) 0)))))
theorem nodeS (s : Nat → V) (B E L x t n : Nat) :
    sat (nodeF B E L x t n) s ↔ Node (s B) (s E) (s L) (s x) (s t) (s n) := by
  simp only [nodeF,Node,andS,exS,valS,rowS,sat,push,Not]
theorem pieceS (s : Nat → V) (w B E L x D t : Nat) :
    sat (pieceF w B E L x D t) s ↔ Piece (s w) (s B) (s E) (s L) (s x) (s D) (s t) := by
  simp only [pieceF,Piece,andS,iffS,nodeS,subS,valS,sat,push]

theorem nodeCongr {E n t s : V} (h : ∀ j, val E n j → (j ∈ t ↔ j ∈ s)) (B L x : V) :
    Node B E L x t n ↔ Node B E L x s n :=
  and_congr_right fun _ => not_congr (exists_congr fun j => and_congr_right (h j))

theorem compatible (H : ZF V) {w B E L x D t A s : V}
    (wf : Founded w E) (a : Piece w B E L x D t) (b : Piece w B E L x A s) :
    ∀ n, n ∈ D → n ∈ A → (n ∈ t ↔ n ∈ s) := by
  obtain ⟨U,h⟩ := sep H D (fun i => i ∈ A ∧ ¬ (i ∈ t ↔ i ∈ s))
    (both (.mem 0 1) (.imp (iffF (.mem 0 2) (.mem 0 3)) .bot))
    (push A (push t fun _ => s)) (by intro; simp only [andS,iffS,sat,push,Not])
  intro n nd na
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,ui,min'⟩ := wf U (fun j m => a.1 j (((h j).mp m).1))
    (fun v => v n ((h n).mpr ⟨nd,na,bad⟩))
  obtain ⟨di,ai,k⟩ := (h i).mp ui
  obtain ⟨d',p⟩ := a.2 i di
  obtain ⟨a',q⟩ := b.2 i ai
  apply k
  exact p.trans ((nodeCongr (fun j l => Classical.byContradiction fun u =>
    min' j l ((h j).mpr ⟨d' j l,a' j l,u⟩)) B L x).trans q.symm)

theorem extendPiece (H : ZF V) {w B E L x D t n : V} (a : Piece w B E L x D t)
    (nw : n ∈ w) (nd : n ∉ D) (below : ∀ j, val E n j → j ∈ D) :
    ∃ A s, Piece w B E L x A s ∧ n ∈ A := by
  obtain ⟨A,hA⟩ := adjunction H D n
  have hit : ∃ s : V, (n ∈ s ↔ Node B E L x t n) ∧ ∀ j, j ∈ D → (j ∈ t ↔ j ∈ s) := by
    by_cases m : Node B E L x t n
    · obtain ⟨s,hs⟩ := adjunction H t n
      refine ⟨s,⟨fun _ => m,fun _ => (hs n).mpr (.inr rfl)⟩,?_⟩
      exact fun j hj => ⟨fun l => (hs j).mpr (.inl l),fun l =>
        ((hs j).mp l).elim id (fun e => (nd (e ▸ hj)).elim)⟩
    · obtain ⟨s,hs⟩ := sep H D (fun z => z ∈ t) (.mem 0 1) (fun _ => t)
        (by intro; simp only [sat,push])
      exact ⟨s,⟨fun l => (nd ((hs n).mp l).1).elim,fun l => (m l).elim⟩,
        fun j hj => ⟨fun l => (hs j).mpr ⟨hj,l⟩,fun l => ((hs j).mp l).2⟩⟩
  obtain ⟨s,k,e⟩ := hit
  refine ⟨A,s,⟨fun i hi => ((hA i).mp hi).elim (a.1 i) (fun l => l.symm ▸ nw),?_⟩,
    (hA n).mpr (.inr rfl)⟩
  intro i hi
  rcases (hA i).mp hi with l|l
  · obtain ⟨c,r⟩ := a.2 i l
    exact ⟨fun j u => (hA j).mpr (.inl (c j u)),(e i l).symm.trans
      (r.trans (nodeCongr (fun j v => e j (c j v)) B L x))⟩
  · subst i
    exact ⟨fun j u => (hA j).mpr (.inl (below j u)),k.trans
      (nodeCongr (fun j v => e j (below j v)) B L x)⟩

/-- Evaluate a well-founded code in any model of the indicated ZF
schemes, even if its internal ω is externally ill-founded. -/
theorem evalExists (H : ZF V) {w E : V} (e : Matrix w E)
    (wf : Founded w E) (B L x : V) : ∃ t, Eval w B E L x t := by
  let s := push w (push B (push E (push L fun _ => x)))
  obtain ⟨D,hD⟩ := sep H w (fun i => ∃ A t, Piece w B E L x A t ∧ i ∈ A)
    (ex (ex (both (pieceF 3 4 5 6 7 1 0) (.mem 2 1)))) s
    (by intro; simp only [s,exS,andS,pieceS,sat,push])
  obtain ⟨T,hT⟩ := sep H w (fun i => ∃ A t, Piece w B E L x A t ∧ i ∈ A ∧ i ∈ t)
    (ex (ex (both (pieceF 3 4 5 6 7 1 0) (both (.mem 2 1) (.mem 2 0))))) s
    (by intro; simp only [s,exS,andS,pieceS,sat,push])
  have matchT (A t : V) (p : Piece w B E L x A t) (i : V) (hi : i ∈ A) :
      i ∈ t ↔ i ∈ T := by
    refine ⟨fun l => (hT i).mpr ⟨p.1 i hi,A,t,p,hi,l⟩,?_⟩
    intro l
    obtain ⟨_,d,r,q,m,n⟩ := (hT i).mp l
    exact (compatible H wf p q i hi m).mpr n
  have u : Piece w B E L x D T := by
    refine ⟨fun i hi => ((hD i).mp hi).1,?_⟩
    intro i hi
    obtain ⟨_,A,t,p,m⟩ := (hD i).mp hi
    obtain ⟨c,k⟩ := p.2 i m
    exact ⟨fun j v => (hD j).mpr ⟨p.1 j (c j v),A,t,p,c j v⟩,
      (matchT A t p i m).symm.trans
        (k.trans (nodeCongr (fun j v => matchT A t p j (c j v)) B L x))⟩
  have all : sub w D := by
    obtain ⟨U,hU⟩ := sep H w (fun i => i ∉ D) (.imp (.mem 0 1) .bot)
      (fun _ => D) (by intro; simp only [sat,push,Not])
    intro i hi
    apply Classical.byContradiction
    intro bad
    obtain ⟨n,m,r⟩ := wf U (fun j l => ((hU j).mp l).1)
      (fun v => v i ((hU i).mpr ⟨hi,bad⟩))
    obtain ⟨nw,nd⟩ := (hU n).mp m
    obtain ⟨A,t,p,k⟩ := extendPiece H u nw nd (fun j l =>
      Classical.byContradiction fun v => r j l ((hU j).mpr ⟨(matrixType e l).2,v⟩))
    exact nd ((hD n).mpr ⟨nw,A,t,p,k⟩)
  exact ⟨T,fun i hi => ((hT i).mp hi).1,fun i hi => (u.2 i (all i hi)).2⟩
end IU4101
