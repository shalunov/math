import IU11121RowsEvaluationStep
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

variable {H₁ : W.obj}

theorem evaluation_exact (P : Presentation O) (g₀ : Generic O G₀)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁) (a b : V.obj) :
    g₀.name a = g₀.name b ↔ evaluate W H₁ (ι a) = evaluate W H₁ (ι b) := by
  obtain ⟨T,tr,mt⟩ := ground_transitive_cover V (V.pair a b)
  have ma := tr _ mt _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have mb := tr _ mt _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨E,em⟩ := name_matching P g₀ bc inside T
  obtain ⟨B,rd⟩ := W.cut (ι T) (push H₁ (push (ι T) (W.env E))) _ (dMismatch W 1 2 3 0)
  have mis (x) : W.mem x B ↔ W.mem x (ι T) ∧ Mismatch W H₁ (ι T) E x := rd x
  have fail (x y) (mx : V.mem x T) (my : V.mem y T)
      (no : ¬ (g₀.name x = g₀.name y ↔ evaluate W H₁ (ι x) = evaluate W H₁ (ι y))) :
      W.mem (ι x) B :=
    (mis _).mpr ⟨(bc.mem _ _).mpr mx,_,_,_,(bc.mem _ _).mpr my,evaluated _ _ _,
      evaluated _ _ _,fun e => no ((em _ _ mx my).symm.trans e)⟩
  by_contra bad
  obtain ⟨s,m,low⟩ := entry_minimal (bc.transitive tr) (B:=B)
    (fun _ z => ((mis _).mp z).1) (fail _ _ ma mb bad)
  obtain ⟨ms,t,u,v,mt',ux,vy,no⟩ := (mis _).mp m
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp ms
  obtain ⟨y,my,rfl⟩ := (bc.members _ _).mp mt'
  rw [ux.unique (evaluated _ _ _),vy.unique (evaluated _ _ _),em _ _ mx my] at no
  refine no (evaluation_step P g₀ bc inside tr my ?_)
  intro w p k z mz
  exact Classical.byContradiction fun n =>
    low _ _ ((bc.edge _ _ _).mpr k) (fail _ _ (trans_child tr mx k) mz n)

theorem evaluation_map (P : Presentation O) (g₀ : Generic O G₀)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁) :
    ∃ j : g₀.Domain → W.obj, Function.Injective j ∧
      (∀ x, j (g₀.name x) = evaluate W H₁ (ι x)) ∧
      (∀ a z, W.mem z (j a) ↔ ∃ b, g₀.mem b a ∧ j b = z) := by
  let j : g₀.Domain → W.obj := Quotient.lift (fun x => evaluate W H₁ (ι x))
    (fun x y e => (evaluation_exact P g₀ bc inside x y).mp (g₀.name_eq.mpr e))
  refine ⟨j,?_,fun _ => rfl,?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := as_name g₀ x
    obtain ⟨b,rfl⟩ := as_name g₀ y
    exact (evaluation_exact P g₀ bc inside _ _).mpr
  intro a z
  obtain ⟨x,rfl⟩ := as_name g₀ a
  change W.mem z (evaluate W H₁ (ι x)) ↔ _
  rw [evaluated_members bc inside]
  constructor
  · rintro ⟨y,p,mp,k,e⟩
    exact ⟨_,(g₀.members _ _).mpr ⟨y,p,mp,k,rfl⟩,e⟩
  rintro ⟨b,m,e⟩
  obtain ⟨y,p,mp,k,rfl⟩ := (g₀.members _ _).mp m
  exact ⟨y,p,mp,k,e⟩

end
end IU11121.Spectra.FreshRows
