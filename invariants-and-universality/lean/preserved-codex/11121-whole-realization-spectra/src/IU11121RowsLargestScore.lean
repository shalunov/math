import IU11121RowsNodeMatrix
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

theorem maximum_bounded (mx : V.mem x X) (bd : V.sub X (V.succ α.val)) :
    ∃ v, V.mem v X ∧ ∀ u, V.mem u X → V.sub u v := by
  have vn (y) (my : V.mem y X) := V.omega_ord.1 _ (V.laws.infinity.1.2 _ α.num) _ (bd _ my)
  have lim (y) (my : V.mem y X) : number V y ≤ α := by
    have lt : number V y < α+1 := by
      rw [ProductSpace.N.lt,num_recover (vn _ my),next_val]
      exact bd _ my
    exact le_of_not_gt fun h => lt.not_ge (step_le.mpr h)
  obtain ⟨B,rd⟩ := V.cut V.omega (push X (V.env α.val))
    (fun z => ∃ y, V.mem y (z 1) ∧ NatAdd V.toSets y (z 0) (z 2))
    (by repeat' first | apply codeNatAdd | apply D.some | apply D.both | apply D.atom)
  have rb (z) : V.mem z B ↔ V.mem z V.omega ∧ ∃ y, V.mem y X ∧ NatAdd V.toSets y z α.val := rd _
  have witness (y) (my : V.mem y X) : ∃ d : Iℕ V, V.mem d.val B ∧ α = number V y+d := by
    obtain ⟨d,eq⟩ := internal_gap (lim y my)
    refine ⟨d,(rb _).mpr ⟨d.num,y,my,?_⟩,eq⟩
    nth_rw 1 [← num_recover (vn _ my)]
    exact add_iff.mpr (congrArg Subtype.val eq)
  obtain ⟨_,m,_⟩ := witness _ mx
  obtain ⟨z,mz,minimal⟩ := V.laws.foundation B (nonempty_set m)
  obtain ⟨nz,y,my,h⟩ := (rb _).mp mz
  let t : Iℕ V := ⟨z,nz⟩
  rw [← num_recover (vn _ my)] at h
  have eq := ProductSpace.N.ext ((add_iff (B:=t)).mp h)
  refine ⟨y,my,?_⟩
  intro u mu
  obtain ⟨d,md,e⟩ := witness u mu
  have td : t ≤ d := le_of_not_gt fun l => minimal _ (ProductSpace.N.lt.mp l) md
  have le : number V u ≤ number V y := le_of_add_le_add_right (a:=t)
    ((add_le_add_right td _).trans_eq (e.symm.trans eq))
  rw [ProductSpace.N.sub,num_recover (vn _ mu),num_recover (vn _ my)] at le
  exact le

def Survives (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p B l s a b : V.obj) :=
  BranchSuccess V κ Φ N p B V.empty l V.empty s a b false

theorem dSurvives (std : StandardApp V) (κ : Measured.Kind) (Φ N p B l s a b : Nat) :
    V.D (fun z => Survives V κ (z Φ) (z N) (z p) (z B) (z l) (z s) (z a) (z b)) := by
  unfold Survives BranchSuccess BranchForm BranchMass
  simp only [Bool.false_eq_true,ite_false]
  unfold NearNorm
  repeat' first | apply dAttains std | apply codeTree std | apply codeRefines std | apply codeNode std | apply codeCell std | apply liftNatAdd | apply D.either | apply D.some | apply D.both | apply D.neg | apply D.imp | apply D.every | apply D.atom | apply lifteq | apply tOne | apply tEmpty | apply tIndex

def ScoreRow (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p B l s J b f : V.obj) :=
  V.Map f J V.omega ∧ ∀ j, V.mem j J → V.sub (V.app f j) b ∧
    Survives V κ Φ N p (V.app B j) l s (V.app f j) b

theorem largest_score (std : StandardApp V) (κ : Measured.Kind) (Φ N p B l s J : V.obj) (b : Iℕ V) :
    ∃ f, ScoreRow V κ Φ N p B l s J b.val f ∧
      ∀ j, V.mem j J → ∀ c : Iℕ V, c ≤ b →
        Survives V κ Φ N p (V.app B j) l s c.val b.val → c ≤ amountAt V f j := by
  obtain ⟨R,rr⟩ := V.relate J (V.succ b.val) (push Φ (push N (push p (push B (push l (push s (V.env b.val)))))))
    (fun z => ∃ A, A = V.app (z 5) (z 0) ∧
      Survives V κ (z 2) (z 3) (z 4) A (z 6) (z 7) (z 1) (z 8))
    (by repeat' first | apply dSurvives std | apply D.some | apply D.both | apply lifteq | apply tApp std | apply tIndex)
  have read (j d) (mj : V.mem j J) (md : V.mem d (V.succ b.val)) :
      V.atPair R j d ↔ Survives V κ Φ N p (V.app B j) l s d b.val := by
    rw [rr.2 _ _ mj md]
    exact ⟨by rintro ⟨_,rfl,h⟩;exact h,fun h => ⟨_,rfl,h⟩⟩
  obtain ⟨Q,rq⟩ := V.relate J V.omega (V.env R)
    (fun z => V.atPair (z 2) (z 0) (z 1) ∧ ∀ y, V.atPair (z 2) (z 0) y → V.sub y (z 1))
    (by sets16410)
  have rule (j d) (m : V.atPair R j d) : V.mem d (V.succ b.val) := by
    obtain ⟨_,_,_,h,e⟩ := rr.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact h
  have inside (c : Iℕ V) (le : c ≤ b) : V.mem c.val (V.succ b.val) := by
    rw [← next_val]
    exact ProductSpace.N.lt.mp (le.trans_lt (plus_incr _ ProductSpace.N.one_pos))
  obtain ⟨f,mf,ev⟩ := select rq (by
    intro j mj
    obtain ⟨X,hx⟩ := V.cut (V.succ b.val) (push R (V.env j))
      (fun z => V.atPair (z 1) (z 2) (z 0)) (by sets16410)
    have zero := inside 0 (ProductSpace.N.nonneg _)
    have xm := (hx _).mpr ⟨zero,(read _ _ mj zero).mpr (.inl rfl)⟩
    obtain ⟨v,mv,maximal⟩ := maximum_bounded xm (α:=b) (fun _ h => ((hx _).mp h).1)
    obtain ⟨sv,rv⟩ := (hx _).mp mv
    exact ⟨v,V.omega_ord.1 _ (V.laws.infinity.1.2 _ b.num) _ sv,rv,
      fun _ m => maximal _ ((hx _).mpr ⟨rule _ _ m,m⟩)⟩)
  refine ⟨f,⟨mf,?_⟩,?_⟩
  · intro j mj
    have m := rule _ _ (show V.atPair R j (V.app f j) from (ev _ mj).1)
    refine ⟨?_,(read _ _ mj m).mp (ev _ mj).1⟩
    rcases (V.mem_succ _ _).mp m with l|e
    · exact (ord_mem V.omega_ord b.num).1 _ l
    rw [e];exact fun _ m => m
  intro j mj c le sv
  rw [amountAt,ProductSpace.N.sub,num_recover (mf.2 _ mj).1]
  exact (ev _ mj).2 _ ((read _ _ mj (inside c le)).mpr sv)

end
end IU11121.Spectra.FreshRows
