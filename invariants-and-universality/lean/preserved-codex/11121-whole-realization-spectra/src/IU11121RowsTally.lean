import IU11121RowsSparseMask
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

def CountPart (V : ZFCModel.{0}) (f i S : V.obj) :=
  ∀ x, V.mem x S ↔ V.atPair f x i

def Tally (V : ZFCModel.{0}) (I : V.obj) (a : V.obj → Iℕ V) (t : Iℕ V) :=
  ∃ X f, FiniteSet V X ∧ V.Map f X I ∧ number V X = t ∧
    ∀ i S, V.mem i I → CountPart V f i S → number V S = a i

theorem part_exists (mf : V.Map f X I) (i : V.obj) : ∃ S, CountPart V f i S := by
  obtain ⟨S,rd⟩ := V.cut X (push f (V.env i)) (fun z => V.atPair (z 1) (z 0) (z 2)) (by sets16410)
  exact ⟨S,fun _ => (rd _).trans ⟨And.right,fun m => ⟨(pair_domain mf m).1,m⟩⟩⟩

theorem part_sub (mf : V.Map f X I) (h : CountPart V f i S) : V.sub S X :=
  fun _ m => (pair_domain mf ((h _).mp m)).1

theorem part_unique (h : CountPart V f i S) (k : CountPart V f i T) : S = T :=
  V.laws.ext _ _ fun _ => (h _).trans (k _).symm

theorem part_injection (mf : V.Map f X I) (mg : V.Map g Y I)
    (le : ∀ i S T, V.mem i I → CountPart V f i S → CountPart V g i T → V.AtMost S T) :
    V.AtMost X Y := by
  obtain ⟨Z,pr⟩ := V.cartesian X Y
  obtain ⟨R,rel⟩ := V.relate I (V.power Z) (push f (V.env g))
    (fun z => ∃ S T, CountPart V (z 2) (z 0) S ∧ CountPart V (z 3) (z 0) T ∧
      V.Map (z 1) S T ∧ V.InjOn (z 1) S) (by unfold CountPart;sets16410)
  obtain ⟨F,mF,ev⟩ := select rel (by
    intro i mi
    obtain ⟨S,hs⟩ := part_exists mf i
    obtain ⟨T,ht⟩ := part_exists mg i
    obtain ⟨u,mu,inj⟩ := le i S T mi hs ht
    refine ⟨u,(V.laws.power_spec _ _).mpr ?_,S,T,hs,ht,mu,inj⟩
    intro w mw
    obtain ⟨x,mx,e⟩ := mu.1 _ mw
    exact (pr _).mpr ⟨_,_,part_sub mf hs _ mx,part_sub mg ht _ (mu.2 _ mx).1,e⟩)
  have parts (i) (mi : V.mem i I) :
      ∃ S T, CountPart V f i S ∧ CountPart V g i T ∧ V.Map (V.app F i) S T ∧
        V.InjOn (V.app F i) S := ev _ mi
  obtain ⟨C,rc⟩ := V.relate X Y (push f (V.env F))
    (fun z => ∃ i u, V.atPair (z 2) (z 0) i ∧ V.atPair (z 3) i u ∧ V.atPair u (z 0) (z 1))
    (by sets16410)
  obtain ⟨w,mw,ew⟩ := select rc (by
    intro x mx
    obtain ⟨S,T,hs,ht,mu,_⟩ := parts _ (mf.2 _ mx).1
    obtain ⟨m,h⟩ := mu.2 _ ((hs _).mpr (mf.2 _ mx).2)
    exact ⟨_,part_sub mg ht _ m,_,_,(mf.2 _ mx).2,(mF.2 _ (mf.2 _ mx).1).2,h⟩)
  have val (x) (mx : V.mem x X) : V.atPair (V.app F (V.app f x)) x (V.app w x) := by
    obtain ⟨i,u,fi,iu,h⟩ := ew _ mx
    change V.atPair f x i at fi
    change V.atPair F i u at iu
    rw [map_at mf fi,map_at mF iu]
    exact h
  have tag (x) (mx : V.mem x X) : V.app g (V.app w x) = V.app f x := by
    obtain ⟨S,T,_,ht,mu,_⟩ := parts _ (mf.2 _ mx).1
    exact map_at mg ((ht _).mp (pair_domain mu (val x mx)).2)
  refine ⟨w,mw,?_⟩
  intro x y mx my e
  have eq : V.app f x = V.app f y := by rw [← tag x mx,← tag y my,e]
  obtain ⟨S,T,hs,_,mu,inj⟩ := parts _ (mf.2 _ mx).1
  have v := val _ my
  rw [← eq] at v
  exact inj x y (pair_domain mu (val x mx)).1 (pair_domain mu v).1
    ((map_at mu (val x mx)).trans (e.trans (map_at mu v).symm))

theorem tally_le (a : Tally V I a₀ α) (b : Tally V I b₀ β)
    (le : ∀ i, V.mem i I → a₀ i ≤ b₀ i) : α ≤ β := by
  obtain ⟨X,f,fx,mf,rfl,fa⟩ := a
  obtain ⟨Y,g,fy,mg,rfl,gb⟩ := b
  apply (number_le fx fy).mp
  apply part_injection mf mg
  intro i S T mi hs ht
  apply (number_le (fin_sub fx (part_sub mf hs)) (fin_sub fy (part_sub mg ht))).mpr
  rw [fa _ _ mi hs,gb _ _ mi ht]
  exact le i mi

theorem tally_congr (a : Tally V I a₀ α) (eq : ∀ i, V.mem i I → a₀ i = b₀ i) :
    Tally V I b₀ α := by
  obtain ⟨X,f,fx,mf,h,ev⟩ := a
  exact ⟨X,f,fx,mf,h,fun _ _ m c => (ev _ _ m c).trans (eq _ m)⟩

end
end IU11121.Spectra.FreshRows
