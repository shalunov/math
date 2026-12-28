import IU11121RowsDecisionBound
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

variable {it : MeasuredIteration V Z V.omegaTwo}

theorem upper_two (ma : V.mem a V.omegaTwo) (mb : V.mem b V.omegaTwo) :
    ∃ t, V.mem t V.omegaTwo ∧ V.mem a t ∧ V.mem b t := by
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  have two := next_inf one V.laws.omegaTwo_spec
  rcases two.1.1.2.2 _ _ ma mb with rfl|h|h
  · obtain ⟨t,m,g⟩ := larger two ma
    exact ⟨_,m,g,g⟩
  · obtain ⟨t,m,g⟩ := larger two mb
    exact ⟨_,m,(ord_mem two.1.1 m).1 _ g _ h,g⟩
  obtain ⟨t,m,g⟩ := larger two ma
  exact ⟨_,m,g,(ord_mem two.1.1 m).1 _ g _ h⟩

def ClosedMap (V : ZFCModel.{0}) (f d : V.obj) :=
  ∀ x y, V.mem x d → V.atPair f x y → V.mem y d

theorem closedMapD (V : ZFCModel.{0}) (f d : Nat) :
    V.D (fun s => ClosedMap V (s f) (s d)) := by unfold ClosedMap; sets16410

theorem closure_unbounded (mf : V.Map f V.omegaTwo V.omegaTwo)
    (ma : V.mem a V.omegaTwo) :
    ∃ d, V.mem d V.omegaTwo ∧ V.mem a d ∧ ClosedMap V f d := by
  have ord := V.laws.omegaTwo_spec.1.1
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨r,hr⟩ := V.relate V.omegaTwo V.omegaTwo (push a (V.env f))
    (fun s => V.mem (s 2) (s 1) ∧ ∀ x y, V.mem x (s 0) → V.atPair (s 3) x y → V.mem y (s 1))
    (by sets16410)
  change V.Rel V.omegaTwo V.omegaTwo r (fun k t =>
    V.mem a t ∧ ∀ x y, V.mem x k → V.atPair f x y → V.mem y t) at hr
  obtain ⟨g,mg,ev⟩ := select hr (by
    intro k mk
    obtain ⟨u,mu,eu⟩ := restrict_map mf (ord.1 _ mk)
    obtain ⟨b,mb,bd⟩ := bounded_next one V.laws.omegaTwo_spec
      (below_next V.laws.omegaTwo_spec one mk) mu
    obtain ⟨t,mt,at',bt⟩ := upper_two ma mb
    refine ⟨t,mt,at',?_⟩
    intro x y mx xy
    rw [← map_at mf xy,← eu _ mx]
    exact (ord_mem ord mt).1 _ bt _ (bd x mx))
  obtain ⟨d,md,h⟩ := wide_closure mg
  have od := ord_mem ord md
  have get (x) (mx : V.mem x d) :
      ∃ k, V.mem k V.omegaTwo ∧ V.mem x k ∧ V.mem (V.app g k) d := by
    obtain ⟨u,mu,eu⟩ := fixed_map mx V.omega
    obtain ⟨k,mk,m,bd⟩ := h.2 _ mu
    have lt := bd _ V.laws.infinity.1.1
    rw [eu _ V.laws.infinity.1.1] at lt
    exact ⟨k,ord.1 _ md _ mk,lt,m⟩
  obtain ⟨k,mk,_,m⟩ := get _ h.1
  refine ⟨d,md,od.1 _ m _ (ev _ mk).1,?_⟩
  intro x y mx xy
  obtain ⟨l,ml,b,u⟩ := get _ mx
  exact od.1 _ u _ ((ev _ ml).2 x y b xy)

theorem triple_club (mf : V.Map f V.omegaTwo V.omegaTwo)
    (mg : V.Map g V.omegaTwo V.omegaTwo) (mh : V.Map h V.omegaTwo V.omegaTwo) :
    ∃ C, Forcing.Club V.toSets V.omegaTwo C ∧
      ∀ d, V.mem d C → ClosedMap V f d ∧ ClosedMap V g d ∧ ClosedMap V h d := by
  obtain ⟨r,hr⟩ := V.relate V.omegaTwo V.omegaTwo (push f (push g (V.env h)))
    (fun s => ∀ y, V.atPair (s 2) (s 0) y ∨ V.atPair (s 3) (s 0) y ∨
      V.atPair (s 4) (s 0) y → V.mem y (s 1)) (by sets16410)
  change V.Rel V.omegaTwo V.omegaTwo r (fun x t =>
    ∀ y, V.atPair f x y ∨ V.atPair g x y ∨ V.atPair h x y → V.mem y t) at hr
  obtain ⟨u,mu,eu⟩ := select hr (by
    intro x mx
    obtain ⟨b,mb,fb,gb⟩ := upper_two (mf.2 _ mx).1 (mg.2 _ mx).1
    obtain ⟨t,mt,bt,ht⟩ := upper_two mb (mh.2 _ mx).1
    refine ⟨t,mt,?_⟩
    rintro y (k|k|k)
    · rw [← map_at mf k]; exact (ord_mem V.laws.omegaTwo_spec.1.1 mt).1 _ bt _ fb
    · rw [← map_at mg k]; exact (ord_mem V.laws.omegaTwo_spec.1.1 mt).1 _ bt _ gb
    rw [← map_at mh k]; exact ht)
  obtain ⟨C,hC⟩ := V.cut V.omegaTwo (V.env u) (fun s => ClosedMap V (s 1) (s 0))
    (by apply closedMapD)
  change ∀ d, V.mem d C ↔ V.mem d V.omegaTwo ∧ ClosedMap V u d at hC
  refine ⟨C,⟨fun _ m => ((hC _).mp m).1,?_,?_⟩,?_⟩
  · intro a ma
    obtain ⟨d,m,v,c⟩ := closure_unbounded mu ma
    exact ⟨d,(hC _).mpr ⟨m,c⟩,v⟩
  · intro d md _ e
    refine (hC _).mpr ⟨md,?_⟩
    intro x y mx xy
    obtain ⟨k,b,a,v⟩ := e x mx
    exact (ord_mem V.laws.omegaTwo_spec.1.1 md).1 _ a _ (((hC _).mp b).2 _ _ v xy)
  intro d m
  obtain ⟨md,cd⟩ := (hC _).mp m
  have get (x y) (mx : V.mem x d)
      (b : V.atPair f x y ∨ V.atPair g x y ∨ V.atPair h x y) : V.mem y d := by
    have k := V.laws.omegaTwo_spec.1.1.1 _ md _ mx
    exact (ord_mem V.laws.omegaTwo_spec.1.1 md).1 _ (cd _ _ mx (mu.2 _ k).2) _ (eu _ k y b)
  exact ⟨fun _ _ a b => get _ _ a (.inl b),fun _ _ a b => get _ _ a (.inr (.inl b)),
    fun _ _ a b => get _ _ a (.inr (.inr b))⟩

end
end IU11121.Spectra.FreshRows
