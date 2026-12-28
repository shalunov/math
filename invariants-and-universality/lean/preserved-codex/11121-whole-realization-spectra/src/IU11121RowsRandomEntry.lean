import IU11121RowsMismatch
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

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

theorem random_entry (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets .random Φ N p T r)
    (nr : Node V.toSets .random N r k)
    (ms : V.mem s T) (sy : V.atPair s i y) (off : ¬V.mem i k) :
    V.Map y V.one V.two ∧ ∃ t P, V.mem t T ∧ V.sub t s ∧
      InternalTree.Cell V.toSets p t i i V.empty P := by
  obtain ⟨l,ns⟩ := labelled tr ms
  have mi := (pair_domain (node_map sc ns) sy).1
  have ik := V.omega_ord.1 _ ns.1 _ mi
  let i₀ : Iℕ V := ⟨i,ik⟩
  let k₀ : Iℕ V := ⟨k,nr.1⟩
  have ki : V.sub k i := ProductSpace.N.sub.mp
    (le_of_not_gt (show ¬ i₀ < k₀ from fun h => off (ProductSpace.N.lt.mp h)))
  obtain ⟨t,nt,ts⟩ := node_truncate sc ns ik ((ord_mem V.omega_ord ns.1).1 _ mi)
  have rt := node_compare sc nr nt ns (tr.2.2 _ ms).1 ts ki
  have mt := (tr.2.2 _ ms).2.1 _ _ nt rt ts
  obtain ⟨_,_,j,n,g,P,c,m,cr,_⟩ := tr.2.2 _ mt
  obtain rfl := node_level nt m
  obtain ⟨rfl,rfl⟩ := cr.2.2.2.2.2.1 rfl
  refine ⟨?_,t,P,mt,ts,c⟩
  rw [← map_at (node_map sc ns) sy]
  exact ns.2.2 _ mi

theorem random_bit (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets .random Φ N p T r)
    (nr : Node V.toSets .random N r k)
    (ms : V.mem s T) (sy : V.atPair s i y) (off : ¬V.mem i k)
    (bc : BaseChange V W ι) (sub : W.sub (ι s) F')
    (hit : MatchesTape W (ι p) (ι T) F' H₁) :
    W.atPair H₁ (ι (V.ordered i V.empty)) (ι (V.app y V.empty)) := by
  obtain ⟨my,t,P,mt,ts,ct⟩ := random_entry sc tr nr ms sy off
  have m : V.mem V.empty V.one := (V.mem_succ _ _).mpr (Or.inr rfl)
  rw [bc.ordered]
  apply hit _ _ _ _ _ _ ((bc.mem _ _).mpr mt)
    (join_sub (V:=W) ((bc.sub _ _).mpr ts) sub) (bc.cell_up tr mt ct)
    (sub _ ((bc.edge _ _ _).mpr sy)) _ _ ((bc.edge _ _ _).mpr (my.2 _ m).2)
  rw [bc.empty]
  exact W.laws.empty_spec _

theorem axis_map (_std : StandardApp V) (sq : V.Product V.omega V.omega J) (mi : V.mem i V.omega) :
    ∃ a, V.Map a V.omega J ∧ V.InjOn a V.omega ∧
      ∀ n, V.mem n V.omega → V.app a n = V.ordered n i := by
  obtain ⟨r,h⟩ := V.relate V.omega J (V.env i)
    (fun e => e 1 = V.ordered (e 0) (e 2)) (by solveTree11121 _std)
  obtain ⟨a,ma,ev⟩ := select h (fun _ m => ⟨_,(sq _).mpr ⟨_,_,m,mi,rfl⟩,rfl⟩)
  change ∀ n, V.mem n V.omega → V.app a n = V.ordered n i at ev
  exact ⟨_,ma,fun _ _ m k e => (ordered_inj (M:=V) ((ev _ m).symm.trans (e.trans (ev _ k)))).1,ev⟩

end
end IU11121.Spectra.FreshRows
