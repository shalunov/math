import IU11121RowsEvaluationExact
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

theorem reverse_table (V : ZFCModel.{0}) (T : V.obj) :
    ∃ R, ∀ x u, V.atPair R u x ↔ V.atPair T x u := by
  obtain ⟨S,tr,m⟩ := ground_transitive_cover V T
  obtain ⟨R,rd⟩ := V.relate S S (V.env T) (fun z => V.atPair (z 2) (z 1) (z 0))
    (by sets16410)
  refine ⟨R,?_⟩
  intro x u
  constructor
  · intro h
    obtain ⟨v,y,mv,my,eq⟩ := rd.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact (rd.2 _ _ mv my).mp h
  intro h
  obtain ⟨mx,mu⟩ := parts_in_hull tr (tr _ m _ h)
  exact (rd.2 _ _ mu mx).mpr h

theorem evaluated_check (P : Presentation O) (g₀ : Generic O G₀)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁)
    (hx : Checked V P.carrier x u) : evaluate W H₁ (ι u) = ι x := by
  obtain ⟨T,labels,m⟩ := hx
  obtain ⟨R,rv⟩ := reverse_table W (ι T)
  refine (evaluated _ _ _).unique ⟨R,?_,(rv _ _).mpr ((bc.edge _ _ _).mpr m)⟩
  intro a b k
  obtain ⟨y,v,k₀,rfl,rfl⟩ := bc.entry ((rv _ _).mp k)
  have l := labels _ _ k₀
  constructor
  · intro t p e _
    obtain ⟨w,_,h,rfl,rfl⟩ := bc.entry e
    obtain ⟨z,mz,et⟩ := l.2 _ _ h
    exact ⟨_,(bc.mem _ _).mpr mz,(rv _ _).mpr ((bc.edge _ _ _).mpr et)⟩
  intro t mt
  obtain ⟨z,mz,rfl⟩ := (bc.members _ _).mp mt
  obtain ⟨w,e,all⟩ := l.1 _ mz
  obtain ⟨p,mp⟩ := g₀.nonempty
  exact ⟨_,_,(bc.edge _ _ _).mpr (all p ((P.valid _).mpr (g₀.valid _ mp))),
    (inside.read bc _).mpr mp,(rv _ _).mpr ((bc.edge _ _ _).mpr e)⟩

theorem map_pair (j : V.obj → W.obj)
    (mem : ∀ a z, W.mem z (j a) ↔ ∃ b, V.mem b a ∧ j b = z) (x y : V.obj) :
    j (V.pair x y) = W.pair (j x) (j y) := by
  apply W.laws.ext
  intro z
  rw [mem,W.laws.pair_spec]
  constructor
  · rintro ⟨t,m,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
  exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem evaluation_lift (P : Presentation O) (g₀ : Generic O G₀)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁) :
    ∃ j : (extension P g₀).obj → W.obj, BaseChange (extension P g₀) W j ∧
      (∀ x, j (check P g₀ x) = ι x) ∧ (∀ x, j (g₀.name x) = evaluate W H₁ (ι x)) := by
  obtain ⟨j,inj,ev,mem⟩ := evaluation_map P g₀ bc inside
  have comm (x) : j (check P g₀ x) = ι x := by
    obtain ⟨u,mu⟩ := labels_total V P.carrier x
    rw [check_eq P g₀ mu,ev,evaluated_check P g₀ bc inside mu]
  refine ⟨j,⟨inj,mem,(comm V.omega).trans bc.omega,?_⟩,comm,ev⟩
  have e := map_pair (V:=extension P g₀) (W:=W) j mem
  intro x y
  unfold IU16410.Sets.ordered IU16410.Sets.singleton
  rw [e,e,e]

end
end IU11121.Spectra.FreshRows
