import IU11121RowsMassSplit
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

theorem more_cylinder (std : StandardApp V) (P : Data V J Z b c g μ)
    (ma : V.mem A b) (fin : FiniteSubset V.toSets K J)
    (md : V.mem D b) (cd : Controls V Z D K) (more : MoreInside V μ A D) :
    ∃ f S, V.Map f K V.two ∧ V.mem S b ∧ Cylinder V.toSets Z K f S ∧ MoreInside V μ A S := by
  obtain ⟨B,rd⟩ := V.cut V.omega (push μ (push A (push Z (push b (V.env K)))))
    (fun z => MoreRows V (z 1) (z 2) (z 3) (z 4) (z 5) (z 0))
    (by apply dMoreRows std)
  obtain ⟨H,th⟩ := tabulate V K D
  have fh := table_small fin.2 th
  have seed := (rd _).mpr ⟨(size_spec fh).1,D,H,md,more,cd,th,(size_spec fh).2⟩
  obtain ⟨n,mn,minimal⟩ := V.laws.foundation B (nonempty_set seed)
  obtain ⟨nn,X,Y,mx,good,cx,ty,eq⟩ := (rd _).mp mn
  have fy := table_small fin.2 ty
  obtain ⟨x,hit⟩ := more_point P good
  obtain ⟨zx,f,mf,fx⟩ := (table_reads P.alg.1 (P.sub mx) fin.1 cx ty _).mp hit
  have mapf := ((ty _).mp mf).1
  obtain ⟨S,ms,cyl,_⟩ := cylinder P.alg fin mapf
  have cs := raw_controls P.alg.1 fin.1 cyl
  have sx : V.sub S X := by
    intro y my
    obtain ⟨zy,agree⟩ := (cyl _).mp my
    exact (evaluates P.alg.1 (P.sub mx) fin.1 cx ty zy mapf
      ((graph_sub mapf ((P.alg.1 _).mp zy) fin.1).mpr agree)).mp mf
  obtain ⟨U,df⟩ := difference V.laws X S
  have mu := P.diff mx ms df
  have cu : Controls V Z U K := by
    intro y v my mv e
    rw [df,df,cx _ _ my mv e,cs _ _ my mv e]
  have dis : Disjoint V.toSets S U := fun _ m l => ((df _).mp l).2 m
  have un : UnionOf V.toSets S U X := by
    intro z
    rw [df]
    exact ⟨fun m => or_iff_not_imp_left.mpr fun no => ⟨m,no⟩,
      fun h => h.elim (sx _) And.left⟩
  refine ⟨f,S,mapf,ms,cyl,(more_split P ma ms mu dis un good).resolve_right ?_⟩
  intro hu
  obtain ⟨L,tl⟩ := tabulate V K U
  have fl := table_small fin.2 tl
  have member := (rd _).mpr ⟨(size_spec fl).1,U,L,mu,hu,cu,tl,(size_spec fl).2⟩
  have absent : ¬V.mem f L := by
    intro l
    obtain ⟨_,z,mz,fz⟩ := (tl _).mp l
    have zz := P.sub mu _ mz
    exact dis z ((cyl _).mpr ⟨zz,(graph_sub mapf ((P.alg.1 _).mp zz) fin.1).mp fz⟩) mz
  have lt := strict_subset fy (table_mono tl ty (fun _ m => ((df _).mp m).1)) mf absent
  have l := ProductSpace.N.lt.mp lt
  rw [show (number V Y).val = n from count_eq_num fy nn eq] at l
  exact minimal _ l member

end
end IU11121.Spectra.FreshRows
