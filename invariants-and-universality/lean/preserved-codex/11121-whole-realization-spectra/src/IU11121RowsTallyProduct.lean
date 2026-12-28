import IU11121RowsTallyAdd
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem tally_collapse (pr : V.Product I J P) (all : Tally V P a₀ α)
    (rows : ∀ i, V.mem i I → Tally V J (fun j => a₀ (V.ordered i j)) (b₀ i)) :
    Tally V I b₀ α := by
  obtain ⟨X,f,fx,mf,e,ev⟩ := all
  obtain ⟨π,τ,mp,mt,eq⟩ := pair_components pr mf
  refine ⟨X,π,fx,mp,e,?_⟩
  intro i S mi hs
  have sx := part_sub mp hs
  obtain ⟨g,mg,read⟩ := restrict_map mt sx
  refine tally_unique ⟨S,g,fin_sub fx sx,mg,rfl,?_⟩ (rows _ mi)
  intro j T mj ht
  refine ev _ _ ((pr _).mpr ⟨_,_,mi,mj,rfl⟩) ?_
  intro x
  rw [ht]
  constructor
  · intro xj
    have mx := (pair_domain mg xj).1
    have h := (mf.2 _ (sx _ mx)).2
    rw [eq _ (sx _ mx),map_at mp ((hs _).mp mx),← read _ mx,map_at mg xj] at h
    exact h
  intro m
  have mx := (pair_domain mf m).1
  obtain ⟨l,r⟩ := ordered_inj (M:=V) ((eq _ mx).symm.trans (map_at mf m))
  have ms := (hs _).mpr (l ▸ (mp.2 _ mx).2)
  have h := (mg.2 _ ms).2
  rw [read _ ms,r] at h
  exact h

theorem tally_collapse_rev (pr : V.Product I J P) (all : Tally V P a₀ α)
    (cols : ∀ j, V.mem j J → Tally V I (fun i => a₀ (V.ordered i j)) (b₀ j)) :
    Tally V J b₀ α := by
  obtain ⟨X,f,fx,mf,e,ev⟩ := all
  obtain ⟨π,τ,mp,mt,eq⟩ := pair_components pr mf
  refine ⟨X,τ,fx,mt,e,?_⟩
  intro j S mj hs
  have sx := part_sub mt hs
  obtain ⟨g,mg,read⟩ := restrict_map mp sx
  refine tally_unique ⟨S,g,fin_sub fx sx,mg,rfl,?_⟩ (cols _ mj)
  intro i T mi ht
  refine ev _ _ ((pr _).mpr ⟨_,_,mi,mj,rfl⟩) ?_
  intro x
  rw [ht]
  constructor
  · intro xi
    have mx := (pair_domain mg xi).1
    have h := (mf.2 _ (sx _ mx)).2
    rw [eq _ (sx _ mx),map_at mt ((hs _).mp mx),← read _ mx,map_at mg xi] at h
    exact h
  intro m
  have mx := (pair_domain mf m).1
  obtain ⟨l,r⟩ := ordered_inj (M:=V) ((eq _ mx).symm.trans (map_at mf m))
  have ms := (hs _).mpr (r ▸ (mt.2 _ mx).2)
  have h := (mg.2 _ ms).2
  rw [read _ ms,l] at h
  exact h

theorem tally_tickets (fi : FiniteSet V I)
    (bound : ∀ i, V.mem i I → a₀ i ≤ β)
    (tickets : ∀ z, V.mem z X ↔ ∃ i x, V.mem i I ∧ V.mem x (a₀ i).val ∧ z = V.ordered i x) :
    Tally V I a₀ (number V X) := by
  obtain ⟨P,pr⟩ := V.cartesian I β.val
  have sub : V.sub X P := by
    intro z mz
    obtain ⟨i,x,mi,mx,e⟩ := (tickets _).mp mz
    exact (pr _).mpr ⟨_,_,mi,ProductSpace.N.sub.mp (bound _ mi) _ mx,e⟩
  obtain ⟨R,rr⟩ := V.relate X I (V.env X)
    (fun z => ∃ x, z 0 = V.ordered (z 1) x) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro z mz
    obtain ⟨i,x,mi,_,e⟩ := (tickets _).mp mz
    exact ⟨i,mi,x,e⟩)
  refine ⟨X,f,fin_sub (finite_prod fi β.finite pr) sub,mf,rfl,?_⟩
  intro i S mi hs
  have prod : V.Product (V.singleton i) (a₀ i).val S := by
    intro z
    rw [hs]
    constructor
    · intro m
      have mz := (pair_domain mf m).1
      obtain ⟨j,x,_,mx,e⟩ := (tickets _).mp mz
      obtain ⟨y,h⟩ := ev _ mz
      have ji := (ordered_inj (M:=V) (e.symm.trans h)).1.trans (map_at mf m)
      subst j
      exact ⟨i,x,(singleton_iff V.laws _ _).mpr rfl,mx,e⟩
    rintro ⟨j,x,mj,mx,rfl⟩
    obtain rfl := (singleton_iff V.laws _ _).mp mj
    have mz := (tickets _).mpr ⟨_,_,mi,mx,rfl⟩
    obtain ⟨y,h⟩ := ev _ mz
    have e := (ordered_inj (M:=V) h).1
    have t := (mf.2 _ mz).2
    rw [show V.app f (V.ordered j x) = j from e.symm] at t
    exact t
  rw [prod_count (fin_single V i) (a₀ i).finite prod,singleton_count,number_val,one_mul]

end
end IU11121.Spectra.FreshRows
