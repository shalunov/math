import IU11121RowsNameEvaluation
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem valuation_step (ih : ∀ z p, V.atPair x z p → V.mem p G → ∃ v, Valued V G z v) :
    ∃ y, Valued V G x y := by
  obtain ⟨H,tr,mx⟩ := ground_transitive_cover V x
  obtain ⟨U,rd⟩ := V.cut H (push x (V.env G))
    (fun s => ∃ p, V.atPair (s 1) (s 0) p ∧ V.mem p (s 2)) (by sets16410)
  obtain ⟨T,tb,all⟩ := valuation_family (G:=G) (X:=U) (fun z mz => by
    obtain ⟨_,p,e,m⟩ := (rd _).mp mz
    exact ih z p e m)
  obtain ⟨y,ey⟩ := V.cut (V.sUnion (V.sUnion T)) (push T (V.env U))
    (fun s => ∃ z, V.mem z (s 2) ∧ V.atPair (s 1) z (s 0)) (by sets16410)
  let A := V.adjoin T (V.ordered x y)
  have up {a b} (m : V.atPair T a b) : V.atPair A a b := (V.adjoin_iff _ _ _).mpr (.inl m)
  refine ⟨y,A,?_,(V.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro a b e
  rcases (V.adjoin_iff _ _ _).mp e with m|eq
  · have d := tb a b m
    constructor
    · intro z p k h
      obtain ⟨w,mw,q⟩ := d.1 _ _ k h
      exact ⟨w,mw,up q⟩
    intro w mw
    obtain ⟨z,p,k,h,q⟩ := d.2 w mw
    exact ⟨z,p,k,h,up q⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  constructor
  · intro z p k h
    have mz := (rd _).mpr ⟨trans_child tr mx k,p,k,h⟩
    obtain ⟨w,q⟩ := all _ mz
    exact ⟨w,(ey _).mpr ⟨second_bound q,z,mz,q⟩,up q⟩
  intro w mw
  obtain ⟨_,z,mz,q⟩ := (ey _).mp mw
  obtain ⟨_,p,k,h⟩ := (rd _).mp mz
  exact ⟨z,p,k,h,up q⟩

theorem valuation_total (V : ZFCModel.{0}) (G x : V.obj) : ∃ y, Valued V G x y := by
  obtain ⟨H,tr,mx⟩ := ground_transitive_cover V x
  obtain ⟨B,rd⟩ := V.cut H (V.env G) (fun s => ¬ ∃ y, Valued V (s 1) (s 0) y)
    (by unfold Valued ValuationTable; sets16410)
  by_contra no
  obtain ⟨a,ma,low⟩ := entry_minimal tr (B:=B) (fun _ m => ((rd _).mp m).1) ((rd _).mpr ⟨mx,no⟩)
  obtain ⟨mt,bad⟩ := (rd _).mp ma
  refine bad (valuation_step ?_)
  intro z p k _
  exact Classical.byContradiction fun h => low _ _ k ((rd _).mpr ⟨trans_child tr mt k,h⟩)

theorem Valued.from_entry (d : Valued V G x y) (k : V.atPair x a p) (h : V.mem p G) :
    ∃ b, V.mem b y ∧ Valued V G a b := by
  obtain ⟨T,tb,e⟩ := d
  obtain ⟨b,m,t⟩ := (tb _ _ e).1 _ _ k h
  exact ⟨b,m,T,tb,t⟩

theorem Valued.to_entry (d : Valued V G x y) (m : V.mem b y) :
    ∃ a p, V.atPair x a p ∧ V.mem p G ∧ Valued V G a b := by
  obtain ⟨T,tb,e⟩ := d
  obtain ⟨a,p,k,h,t⟩ := (tb _ _ e).2 _ m
  exact ⟨a,p,k,h,T,tb,t⟩

theorem Valued.unique (d : Valued V G x y) (d' : Valued V G x z) : y = z := by
  obtain ⟨H,tr,mx⟩ := ground_transitive_cover V x
  obtain ⟨B,rd⟩ := V.cut H (V.env G)
    (fun s => ∃ y z, Valued V (s 1) (s 0) y ∧ Valued V (s 1) (s 0) z ∧ y ≠ z)
    (by unfold Valued ValuationTable; sets16410)
  by_contra ne
  obtain ⟨a,ma,low⟩ := entry_minimal tr (B:=B) (fun _ m => ((rd _).mp m).1)
    ((rd _).mpr ⟨mx,y,z,d,d',ne⟩)
  obtain ⟨mt,u,v,h,k,no⟩ := (rd _).mp ma
  have sub {u v} (l : Valued V G a u) (r : Valued V G a v) : V.sub u v := by
    intro b mb
    obtain ⟨c,p,e,mp,z₀⟩ := l.to_entry mb
    obtain ⟨t,m,w⟩ := r.from_entry e mp
    have eq : b = t := Classical.byContradiction fun n =>
      low _ _ e ((rd _).mpr ⟨trans_child tr mt e,b,t,z₀,w,n⟩)
    exact eq.symm ▸ m
  exact no (sub_eq (V:=V) (sub h k) (sub k h))

def evaluate (V : ZFCModel.{0}) (G x : V.obj) := (valuation_total V G x).choose

theorem evaluated (V : ZFCModel.{0}) (G x : V.obj) : Valued V G x (evaluate V G x) :=
  (valuation_total V G x).choose_spec

end
end IU11121.Spectra.FreshRows
