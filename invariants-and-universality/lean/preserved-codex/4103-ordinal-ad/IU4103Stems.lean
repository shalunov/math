import IU4103Blocked
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}
variable {o β κ γ : V}

theorem stemExists (H : ZF V) (a' : Board w t d z o) (x k : V) :
    ∃ p, maps p k w ∧ stem o x k p := by
  obtain ⟨p,g,e⟩ := makeGraph (A:=el k) (B:=el w) H ⟨k,fun _ => Iff.rfl⟩
    (fun j y => (j ∈ x ∧ y = o) ∨ (j ∉ x ∧ y = z))
    (ex (both (pairF 1 2 0)
      (alt (both (.mem 2 3) (.eq 0 4)) (both (.imp (.mem 2 3) .bot) (.eq 0 5)))))
    (push x (push o (fun _ => z))) (by intros; simp only [exS,andS,pairS,orS,sat,Not,push])
    (fun _ _ _ u => u.elim (fun p => p.2.symm ▸ a'.one) (fun p => p.2.symm ▸ a'.zero)) (by
      intro j _
      by_cases yes : j ∈ x
      · exact ⟨o,fun _ => ⟨fun u => u.elim And.right (fun p => (p.1 yes).elim),
          fun q => .inl ⟨yes,q⟩⟩⟩
      · exact ⟨z,fun _ => ⟨fun u => u.elim (fun p => (yes p.1).elim) And.right,
          fun q => .inr ⟨yes,q⟩⟩⟩)
  refine ⟨p,g,?_⟩
  intro j jk
  exact ⟨fun jx => (e j o).mpr ⟨jk,.inl ⟨jx,rfl⟩⟩,
    fun v => ((e _ _).mp v).2.elim And.left (fun u => (a'.diff u.2.symm).elim)⟩

theorem firstDifference (H : ZF V) (ow : ord w) (xw : sub x w) (yw : sub y w)
    (ne : x ≠ y) : ∃ k, k ∈ w ∧ agreesBelow k x y ∧ ¬ (k ∈ x ↔ k ∈ y) := by
  have yes : ∃ k, k ∈ w ∧ ¬ (k ∈ x ↔ k ∈ y) := by
    apply Classical.byContradiction
    intro n'
    have same (j : V) (jw : j ∈ w) : j ∈ x ↔ j ∈ y :=
      Classical.byContradiction fun q => n' ⟨j,jw,q⟩
    exact ne (ext H fun j => ⟨fun jx => (same j (xw j jx)).mp jx,fun jy => (same j (yw j jy)).mpr jy⟩)
  obtain ⟨k,kw,p,b⟩ := firstExists H ow (fun i => ¬ (i ∈ x ↔ i ∈ y))
    (.imp (iffF (.mem 0 1) (.mem 0 2)) .bot)
    (push x (fun _ => y)) (by intro; simp only [sat,iffS,Not,push]) yes
  exact ⟨k,kw,fun j jk => Classical.byContradiction (b j jk),p⟩

theorem blockedUnique (H : ZF V) (a' : Board w t d z o)
    (g : maps f w B) (cat : catalogue w f) (gs : strategy w s)
    (xw : sub x w) (yw : sub y w) (eq : agreesBelow i x y)
    (u : blocked f w t o s x i h) (v : blocked f w t o s y i h) : x = y := by
  apply Classical.byContradiction
  intro ne
  have ow := omegaOrd H a'.nat
  obtain ⟨k,kw,l,diff⟩ := firstDifference H ow xw yw ne
  have iw := a'.turn.1 _ u.1
  have ik : le i k := (comparable H ow iw kw).elim id (fun ki => (diff (eq k ki)).elim)
  obtain ⟨p,pm,st⟩ := stemExists H a' x k
  obtain ⟨n,node'⟩ := cat p k ⟨k,kw,pm⟩ kw
  have nw : n ∈ w := by
    obtain ⟨q,r,_⟩ := node'
    exact (typed g r).1
  obtain ⟨j,jw,sj⟩ := a'.nat.1.2 i iw
  obtain ⟨r,e⟩ := appendExists H h i n
  obtain ⟨b,q⟩ := total gs (show history w r from ⟨j,jw,appendMaps H u.2.1 sj nw e⟩)
  have mismatch {a : V} (m : blocked f w t o s a i h) (t' : stem o a k p) :
      k ∈ a ↔ b ≠ o := by
    have no : ¬ (k ∈ a ↔ b = o) := fun z' =>
      m.2.2.2 ⟨n,nw,r,b,k,e,q,⟨kw,ik,p,node',pm,t'⟩,z'⟩
    exact ⟨fun ka bo => no (iff_of_true ka bo),fun n' =>
      Classical.byContradiction fun nka => no (iff_of_false nka n')⟩
  exact diff ((mismatch u st).trans
    (mismatch v (fun j jk => (l j jk).symm.trans (st j jk))).symm)

theorem countableByBlocks (H : ZF V) (a' : Board w t d z o) (g : maps f w B)
    (cat : catalogue w f) (gs : strategy w s) (bits : ∀ x, x ∈ U → sub x w)
    (win : ∀ r, maps r w w → obey w t s r False → ¬ queryWin f w t o U r) :
    emb (el U) (el w) := by
  refine injectIndex H (omegaOrd H a'.nat) (obstruction f w t o s)
    (obstructionF 2 3 4 5 6 1 0) (push f (push w (push t (push o (fun _ => s)))))
    (by intros; simp only [obstructionS,push]) ?_ ?_
  · intro x hx
    obtain ⟨i,h,u⟩ := blockedExists H a'.nat a'.turn gs win hx
    have iw := a'.turn.1 _ u.1
    obtain ⟨p,pm,st⟩ := stemExists H a' x i
    obtain ⟨y,q,v,e⟩ := cat p i ⟨i,iw,pm⟩ iw
    obtain ⟨n,c,l,r⟩ := cat h y ⟨i,iw,u.2.1⟩ (typed g v).1
    exact ⟨n,(typed g l).1,i,h,y,p,⟨c,l,r⟩,u,⟨q,v,e⟩,st⟩
  · rintro x y n hx hy _ ⟨i,h,z',p,v,u,pc,st⟩ ⟨j,k,b,q,v',u',qc,st'⟩
    obtain ⟨rfl,rfl⟩ := atNodeInj g v v'
    obtain ⟨rfl,rfl⟩ := atNodeInj g pc qc
    exact blockedUnique H a' g cat gs (bits x hx) (bits y hy)
      (fun m mi => (st m mi).trans (st' m mi).symm) u u'
end IU4103
