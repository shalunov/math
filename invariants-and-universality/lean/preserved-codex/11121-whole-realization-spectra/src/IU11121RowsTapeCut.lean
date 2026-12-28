import IU11121RowsFiniteTape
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

def TapeCut (V : ZFCModel.{0}) (κ : Measured.Kind) (N K l : V.obj) :=
  ∀ i j, V.mem i l → V.mem j (arity V.toSets κ N i) → V.atPair K i j

theorem tape_cut (sc : Scale V.toSets Φ N) (sq : V.Product V.omega V.omega J)
    (κ : Measured.Kind) (l : Iℕ V) (fin : FiniteSubset V.toSets A J) :
    ∃ K, FiniteSubset V.toSets K J ∧ V.sub A K ∧ TapeCut V κ N K l.val := by
  obtain ⟨f,mf,v⟩ : ∃ f, V.Map f l.val V.omega ∧
      ∀ i, V.mem i l.val → V.app f i = arity V.toSets κ N i := by
    cases κ
    case random => exact fixed_map (V.laws.infinity.1.2 _ V.laws.infinity.1.1) l.val
    case star => exact restrict_map sc.2.1 (V.omega_ord.1 _ l.num)
  obtain ⟨b,bd⟩ := numeric_image_bound l.finite mf
  obtain ⟨C,p⟩ := V.cartesian l.val b.val
  have cj : V.sub C J := by
    intro z mz
    obtain ⟨i,j,mi,mj,rfl⟩ := (p _).mp mz
    exact (sq _).mpr ⟨_,_,V.omega_ord.1 _ l.num _ mi,V.omega_ord.1 _ b.num _ mj,rfl⟩
  obtain ⟨K,m,ak,ck⟩ := finite_join fin (show FiniteSubset V.toSets C J from
    ⟨cj,finite_prod l.finite b.finite p⟩)
  refine ⟨K,m,ak,?_⟩
  intro i j mi mj
  have lt := bd _ mi
  rw [v _ mi] at lt
  exact ck _ ((p _).mpr ⟨_,_,mi,(ord_mem V.omega_ord b.num).1 _ lt _ mj,rfl⟩)

theorem MatchesTape.larger (hit : MatchesTape V p T s w) (sub : V.sub w x) :
    MatchesTape V p T s x :=
  fun _ _ _ _ _ _ mt ts c y _ _ a h => sub _ (hit _ _ _ _ _ _ mt ts c y _ _ a h)

theorem MatchesTape.restricted (hit : MatchesTape V p T s x)
    (nd : Node V.toSets κ N s k) (cut : TapeCut V κ N K l)
    (kl : V.sub k l) (mw : V.Map w K V.two) (mx : V.Map x J V.two)
    (wx : V.sub w x) : MatchesTape V p T s w := by
  obtain ⟨_,ms⟩ := nd.2.1
  intro t i n g P y mt ts c sy j b yb miss
  have mi := (pair_domain ms sy).1
  have my := nd.2.2 _ mi
  rw [map_at ms sy] at my
  have m := cut i j (kl _ mi) (pair_domain my yb).1
  have e := (map_at mx (wx _ (mw.2 _ m).2)).symm.trans
    (map_at mx (hit _ _ _ _ _ _ mt ts c sy _ _ yb miss))
  exact e ▸ (mw.2 _ m).2

def LiveTape (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T w : V.obj) :=
  ∀ s k, V.mem s T → Node V.toSets κ N s k → MatchesTape V p T s w →
    ∃ v, Child V.toSets κ N T s k v ∧ MatchesTape V p T v w

theorem liveTapeD (std : StandardApp V) (κ : Measured.Kind) (N p T w : Nat) :
    V.D (fun z => LiveTape V κ (z N) (z p) (z T) (z w)) := by
  unfold LiveTape
  repeat' first | apply matchesTapeD std | apply codeNode std | apply codeChild std |
    apply D.every | apply D.imp | apply D.some | apply D.atom | apply D.both

theorem tape_success (ol : V.Ordinal l) (sp : Space V J Z)
    (cut : TapeCut V κ N K l) (tab : Table V K S E)
    (sub : V.sub S Z) (live : ∀ x, V.mem x S → LiveTape V κ N p T x)
    (ok : ∀ x, V.mem x S → ∀ s, V.mem s T → MatchesTape V p T s x → ¬V.mem s B) :
    TapeSuccess V κ N p T B l E := by
  intro w m s k ms nd hit kl
  obtain ⟨mw,x,mx,wx⟩ := (tab _).mp m
  have h := hit.larger wx
  refine ⟨ok _ mx _ ms h,?_⟩
  intro below
  obtain ⟨v,cv,t⟩ := live _ mx _ _ ms nd h
  have le : V.sub (V.succ k) l := by
    intro u mu
    rcases (V.mem_succ _ _).mp mu with m|rfl
    · exact ol.1 _ below _ m
    exact below
  exact ⟨v,cv,t.restricted cv.2.1 cut le mw ((sp _).mp (sub _ mx)) wx⟩

end
end IU11121.Spectra.FreshRows
