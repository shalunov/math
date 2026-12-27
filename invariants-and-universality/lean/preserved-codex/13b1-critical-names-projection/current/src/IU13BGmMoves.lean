import IU13BModelSquare

/-! A Cantor Wadge round. I writes a bit. II sees that bit and either
passes or writes a pair. A strategy bit is a set of finite histories at
which that bit is one. The first tape is I's input, followed by the
emission mask and the two raw answer tapes. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}

def same (M : ZFCModel.{u}) (n x y : M.obj) :=
  ∀ j, M.mem j n → (M.mem j x ↔ M.mem j y)

def part (M : ZFCModel.{u}) (n x a : M.obj) :=
  ∀ i, M.mem i a ↔ M.mem i n ∧ M.mem i x

def playBit (M : ZFCModel.{u}) (S i n x e u v : M.obj) :=
  ∃ a b c d p q r, part M n x a ∧ part M i e b ∧ part M i u c ∧ part M i v d ∧
    p = M.ordered a b ∧ q = M.ordered c d ∧ r = M.ordered p q ∧ M.atPair S i r

theorem playBit_def (M : ZFCModel.{u}) (S i n x e u v : Nat) :
    M.D (fun s => playBit M (s S) (s i) (s n) (s x) (s e) (s u) (s v)) := by
  unfold playBit part
  int16410

theorem same.restrict (p : same M n x x') (s : M.sub i n) : same M i x x' :=
  fun _ h => p _ (s _ h)

theorem same.next (p : same M i x x') (b : M.mem i x ↔ M.mem i x') :
    same M (M.succ i) x x' := by
  intro j h
  rcases (M.mem_succ _ _).mp h with l|rfl
  · exact p _ l
  · exact b

theorem part.change {a : M.obj} (p : part M n x a) (s : same M n x x') :
    part M n x' a := fun j => (p j).trans (and_congr_right (s j))

theorem playBit_congr (S : M.obj) (p : same M n x x') (q : same M i e e')
    (r : same M i u u') (s : same M i v v') :
    playBit M S i n x e u v ↔ playBit M S i n x' e' u' v' := by
  constructor
  · rintro ⟨a,b,c,d,j,k,l,t,w,y,z,g⟩
    exact ⟨a,b,c,d,j,k,l,t.change p,w.change q,y.change r,z.change s,g⟩
  · rintro ⟨a,b,c,d,j,k,l,t,w,y,z,g⟩
    exact ⟨a,b,c,d,j,k,l,t.change (fun h t => (p h t).symm),
      w.change (fun h t => (q h t).symm),y.change (fun h t => (r h t).symm),
      z.change (fun h t => (s h t).symm),g⟩

def followsI (M : ZFCModel.{u}) (S i x e u v : M.obj) :=
  M.mem i x ↔ playBit M S i i x e u v

def followsII (M : ZFCModel.{u}) (H U V i x e u v : M.obj) :=
  ∃ n, n = M.succ i ∧ (M.mem i e ↔ playBit M H i n x e u v) ∧
    (M.mem i u ↔ playBit M U i n x e u v) ∧ (M.mem i v ↔ playBit M V i n x e u v)

def run (M : ZFCModel.{u}) (S H U V n x e u v : M.obj) :=
  ∀ i, M.mem i n → followsI M S i x e u v ∧ followsII M H U V i x e u v

theorem run_def (M : ZFCModel.{u}) (S H U V n x e u v : Nat) :
    M.D (fun s => run M (s S) (s H) (s U) (s V) (s n) (s x) (s e) (s u) (s v)) := by
  unfold run followsI followsII
  repeat first | apply playBit_def | apply D.succEq | apply D.every | apply D.some |
    apply D.iff | apply D.atom | apply D.both | apply D.imp

def agree (M : ZFCModel.{u}) (i x e u v x' e' u' v' : M.obj) :=
  same M i x x' ∧ same M i e e' ∧ same M i u u' ∧ same M i v v'

theorem synchronize (o : M.Ordinal n)
    (first : same M n x x' ∨ ∃ S, ∀ i, M.mem i n →
      followsI M S i x e u v ∧ followsI M S i x' e' u' v')
    (second : (same M n e e' ∧ same M n u u' ∧ same M n v v') ∨
      ∃ H U V, ∀ i, M.mem i n →
        followsII M H U V i x e u v ∧ followsII M H U V i x' e' u' v') :
    agree M n x e u v x' e' u' v' := by
  obtain ⟨B,b⟩ := M.cut n (push x (push e (push u (push v (push x' (push e' (push u' (M.env v'))))))))
    (fun s => ¬((M.mem (s 0) (s 1) ↔ M.mem (s 0) (s 5)) ∧
      (M.mem (s 0) (s 2) ↔ M.mem (s 0) (s 6)) ∧
      (M.mem (s 0) (s 3) ↔ M.mem (s 0) (s 7)) ∧
      (M.mem (s 0) (s 4) ↔ M.mem (s 0) (s 8)))) (by int16410)
  let a (j) := (M.mem j x ↔ M.mem j x') ∧ (M.mem j e ↔ M.mem j e') ∧
    (M.mem j u ↔ M.mem j u') ∧ (M.mem j v ↔ M.mem j v')
  change ∀ j, M.mem j B ↔ M.mem j n ∧ ¬a j at b
  have all (j) (hj : M.mem j n) : a j := by
    apply Classical.byContradiction
    intro no
    obtain ⟨i,hi,d⟩ := M.laws.foundation B (nonempty_set ((b _).mpr ⟨hj,no⟩))
    obtain ⟨t,out⟩ := (b _).mp hi
    have prev (z) (hz : M.mem z i) : a z := Classical.byContradiction fun k =>
      d z hz ((b _).mpr ⟨o.1 _ t _ hz,k⟩)
    have p : same M i x x' := fun z hz => (prev z hz).1
    have q : same M i e e' := fun z hz => (prev z hz).2.1
    have r : same M i u u' := fun z hz => (prev z hz).2.2.1
    have s : same M i v v' := fun z hz => (prev z hz).2.2.2
    have w : M.mem i x ↔ M.mem i x' := by
      rcases first with f|⟨S,z⟩
      · exact f _ t
      exact (z i t).1.trans ((playBit_congr S p q r s).trans (z i t).2.symm)
    rcases second with ⟨a₁,a₂,a₃⟩|⟨H,U,V,z⟩
    · exact out ⟨w,a₁ _ t,a₂ _ t,a₃ _ t⟩
    obtain ⟨⟨_,rfl,f,g,k⟩,_,rfl,f',g',k'⟩ := z i t
    exact out ⟨w,f.trans ((playBit_congr H (p.next w) q r s).trans f'.symm),
      g.trans ((playBit_congr U (p.next w) q r s).trans g'.symm),
      k.trans ((playBit_congr V (p.next w) q r s).trans k'.symm)⟩
  exact ⟨fun _ l => (all _ l).1,fun _ l => (all _ l).2.1,
    fun _ l => (all _ l).2.2.1,fun _ l => (all _ l).2.2.2⟩

theorem compare_runs (o : M.Ordinal n) (h : run M S H U V n x e u v)
    (h' : run M S H U V n x' e' u' v') : agree M n x e u v x' e' u' v' :=
  synchronize o (.inr ⟨S,fun i l => ⟨(h i l).1,(h' i l).1⟩⟩)
    (.inr ⟨H,U,V,fun i l => ⟨(h i l).2,(h' i l).2⟩⟩)

end IU13B.ModelBT.Wadge
