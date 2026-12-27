import IU13BWRead

/-! Keep the presentation in the domain of the elementary map. The
ordinal labels denote the original conditions for the original generic. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

theorem LabelOrder.fixed (d : LabelOrder A b f D R) (v : levels M θ H) (o : M.Ordinal θ)
    (e : Elementary M (M.app H θ) N j) (n : M.isTrans N)
    (ik : M.InfiniteCard κ) (k : M.mem κ θ)
    (fix : ∀ i, M.mem i κ → M.app j i = i) (p : M.mem b κ) :
    M.mem D (M.app H θ) ∧ M.app j D = D ∧ M.mem R (M.app H θ) ∧ M.app j R = R := by
  have a := below_top k
  have l := below_top (o.1 _ k _ p)
  have m : M.mem D (M.app H κ) :=
    (v.2 _ a _).mpr ⟨b,p,fun x h => v.ordinals o l _ (d.2.1 _ h)⟩
  exact ⟨v.sub_top o a _ m,e.fix_level v o ik a n fix m,
    e.fix_relation v o ik a n fix p d.2.2.1⟩

theorem read_preserved {T : (extension A g).obj} (tf : LabelFilter A g f T)
    (m : M.Map f A.carrier b) {u w : M.obj}
    (o : M.Ordinal θ) (v : levels M θ H)
    (lt : M.mem w θ) (bl : M.mem b l) (lu : M.mem l u) (uw : M.mem u w)
    (r : ∀ t, M.mem t (M.app H w) → (M.mem t B ↔ M.mem t (M.app j B))) :
    ∀ x, M.mem x (M.app H l) → (Read A g T B x ↔ Read A g T (M.app j B) x) := by
  intro x hx
  rw [read_iff A g tf,read_iff A g tf]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have uθ := o.1 _ lt _ uw
  have lθ := o.1 _ uθ _ lu
  have k := o.2.1 _ lθ _ bl _ (m.2 _ ((A.valid _).mpr (g.valid _ hp))).1
  exact r _ (Emb.ordered_at v (below_top uθ) (below_top lt) lu uw hx
    (v.ordinals o (below_top lθ) _ k))

def UpTo (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T U : (extension A g).obj) (V δ D R B κ : M.obj) :=
  ∀ l, M.mem κ l → M.mem l δ → ∀ θ, M.Ordinal θ → M.mem δ θ →
    ∃ H N j, levels M θ H ∧ M.isTrans N ∧ Elementary M (M.app H θ) N j ∧
      M.mem κ (M.app H θ) ∧ (∀ i, M.mem i κ → M.app j i = i) ∧ M.mem l (M.app j κ) ∧
      M.sub (M.app V l) N ∧ (∀ x, M.mem x (M.app V κ) → M.app j x = x) ∧
      M.mem D (M.app H θ) ∧ M.app j D = D ∧ M.mem R (M.app H θ) ∧ M.app j R = R ∧
      M.mem B (M.app H θ) ∧ ∀ x, M.mem x (M.app V l) →
        ((extension A g).mem (check A g x) U ↔ Read A g T (M.app j B) x)

theorem up_to {T U : (extension A g).obj} (tf : LabelFilter A g f T)
    (m : M.Map f A.carrier b) (d : LabelOrder A b f D R)
    (h : Inaccessible M δ) (v : levels M δ V)
    (ik : M.InfiniteCard κ) (k : M.mem κ δ) (p : M.mem b κ)
    (s : StrongBelow M δ B κ)
    (eval : ∀ x, M.mem x (M.app V δ) →
      ((extension A g).mem (check A g x) U ↔ Read A g T B x)) :
    UpTo A g T U V δ D R B κ := by
  intro l kl ld θ o a
  have i : M.InfiniteCard δ := ⟨h.1,.inr h.2.1⟩
  obtain ⟨u,ud,lu⟩ := larger i ld
  obtain ⟨w,wd,uw⟩ := larger i ud
  have lw := h.1.1.2.1 _ wd _ uw _ lu
  obtain ⟨H,N,j,t,n,e,mb,mk,fix,high,incl,r⟩ :=
    s _ (h.1.1.2.1 _ wd _ lw _ kl) wd _ o a
  have kθ := o.1 _ a _ k
  have wθ := o.1 _ a _ wd
  have el := t.agree v o (below_top a) (below_top ld)
  obtain ⟨md,fd,mr,fr⟩ := d.fixed A t o e n ik kθ fix p
  refine ⟨H,N,j,t,n,e,mk,fix,e.map_trans n mk ik.1.1.1 _ high _ lw,?_,?_,
    md,fd,mr,fr,mb,?_⟩
  · rw [← el]
    exact fun _ z => incl _ (t.mono o (below_top wθ) lw _ z)
  · rw [← t.agree v o (below_top a) (below_top k)]
    exact fun _ z => e.fix_level t o ik (below_top kθ) n fix z
  · intro x hx
    refine (eval x (v.mono h.1.1 (at_top _ _) ld x hx)).trans ?_
    rw [← el] at hx
    exact read_preserved A g tf m o t wθ (h.1.1.2.1 _ ld _ kl _ p) lu uw r x hx

end IU13B1.SmallNames
