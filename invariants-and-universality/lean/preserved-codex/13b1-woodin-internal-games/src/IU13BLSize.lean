import IU13BLAtoms

/-! The ground rank contains the required table and tuple domains. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU13B1.SmallNames
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
  {θ H Y : M.obj}

theorem rank_rows (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H)
    (mx : M.mem X (M.app H θ)) (my : M.mem Y (M.app H θ)) :
    ∃ a, M.mem a θ ∧ ∀ W, Rows M X Y W → M.mem W (M.app H a) := by
  obtain ⟨a,m,x,y⟩ := SmallNames.common_bound o h mx my
  have l := lim _ m
  have u := lim _ l
  have k := lim _ u
  refine ⟨_,k,fun W r => (h.2 _ (below_top k) _).mpr ⟨_,at_top _ _,?_⟩⟩
  intro z hz
  obtain ⟨p,q,a',b',rfl⟩ := r _ hz
  exact Emb.ordered_at h (below_top l) (below_top u) (at_top _ _) (at_top _ _) (x _ a') (y _ b')

theorem rank_tuples (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H)
    (mn : M.mem n (M.app H θ)) (mw : M.mem W (M.app H θ)) (c : codes M n W U) :
    M.mem U (M.app H θ) := by
  obtain ⟨a,m,r⟩ := rank_rows o lim h mn mw
  refine (h.2 _ (at_top _ _) _).mpr ⟨a,m,fun s hs => r s ?_⟩
  have f := (c _).mp hs
  intro t ht
  obtain ⟨p,q,rfl⟩ := f.1 _ ht
  exact ⟨_,_,q,(f.2 _ q).1,rfl⟩

theorem actual_tuples (c : codes M n W U) (ne : ∃ x, M.mem x W) :
    Tuples M n W U := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨s,m,_⟩ := Emb.constant n hx
  refine ⟨fun _ h => (c _).mp h,⟨_,(c _).mpr m⟩,?_⟩
  intro i hi r hr y hy
  obtain ⟨z,v,d,k⟩ := Emb.change_at (a := i) ((c _).mp hr) hy
  exact ⟨_,(c _).mpr v,d,k hi⟩

def FitsTables (M : ZFCModel.{0}) (R U X : M.obj) :=
  ∀ A, Rows M R U A → M.mem A X

theorem has_tables (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H)
    (mr : M.mem R (M.app H θ)) (mu : M.mem U (M.app H θ)) :
    FitsTables M R U (M.app H θ) := by
  obtain ⟨a,m,r⟩ := rank_rows o lim h mr mu
  exact fun _ p => h.mono o (at_top _ _) m _ (r _ p)

end IU13B1.Large.Lift
