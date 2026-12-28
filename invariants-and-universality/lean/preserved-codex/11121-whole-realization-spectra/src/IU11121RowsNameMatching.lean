import IU11121RowsEvaluateTotal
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

variable {H₁ T₁ E₁ : W.obj}

theorem BaseChange.transitive (bc : BaseChange V W ι) (tr : V.isTrans T) :
    W.isTrans (ι T) := by
  intro y my x mx
  obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp my
  obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mx
  exact (bc.mem _ _).mpr (tr _ mv _ mu)

theorem BaseChange.entry (bc : BaseChange V W ι) {u v : W.obj} (k : W.atPair (ι x) u v) :
    ∃ a p, V.atPair x a p ∧ ι a = u ∧ ι p = v := by
  obtain ⟨T,tr,m⟩ := ground_transitive_cover V x
  have tr' := bc.transitive tr
  obtain ⟨l,r⟩ := parts_in_hull tr' (tr' _ ((bc.mem _ _).mpr m) _ k)
  obtain ⟨a,_,rfl⟩ := (bc.members _ _).mp l
  obtain ⟨p,_,rfl⟩ := (bc.members _ _).mp r
  exact ⟨a,p,(bc.edge _ _ _).mp k,rfl,rfl⟩

def ContainsFilter (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (G₀ : Set V.obj) (H₁ : W.obj) :=
  ∀ w, W.mem w H₁ ↔ ∃ p ∈ G₀, ι p = w

theorem ContainsFilter.read (inside : ContainsFilter V W ι G₀ H₁) (bc : BaseChange V W ι)
    (p : V.obj) : W.mem (ι p) H₁ ↔ p ∈ G₀ :=
  ⟨fun m => by
    obtain ⟨q,mq,e⟩ := (inside _).mp m
    exact bc.inject e ▸ mq,fun m => (inside _).mpr ⟨p,m,rfl⟩⟩

theorem evaluated_members (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁)
    (x : V.obj) (b : W.obj) :
    W.mem b (evaluate W H₁ (ι x)) ↔
      ∃ a p, p ∈ G₀ ∧ V.atPair x a p ∧ evaluate W H₁ (ι a) = b := by
  constructor
  · intro m
    obtain ⟨u,v,k,h,t⟩ := (evaluated W H₁ (ι x)).to_entry m
    obtain ⟨a,p,e,rfl,rfl⟩ := bc.entry k
    exact ⟨a,p,(inside.read bc _).mp h,e,(evaluated _ _ _).unique t⟩
  rintro ⟨a,p,mp,e,rfl⟩
  obtain ⟨z,m,t⟩ := (evaluated W H₁ (ι x)).from_entry
    ((bc.edge _ _ _).mpr e) ((inside.read bc _).mpr mp)
  exact (t.unique (evaluated _ _ _)) ▸ m

theorem name_matching (P : Presentation O) (g₀ : Generic O G₀)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁) (T : V.obj) :
    ∃ E, ∀ a b, V.mem a T → V.mem b T →
      (W.atPair E (ι a) (ι b) ↔ g₀.name a = g₀.name b) := by
  obtain ⟨S,sq⟩ := V.cartesian T T
  obtain ⟨L,rd⟩ := V.relate S P.carrier (V.env P.edges)
    (fun s => ∃ a b, s 0 = V.ordered a b ∧ Bisim V (s 2) (s 1) a b) (by
      apply D.some
      apply D.some
      apply D.both _ (dBisim V 7 3 1 0)
      sets16410)
  obtain ⟨E,ev⟩ := W.relate (ι T) (ι T) (push H₁ (W.env (ι L)))
    (fun s => ∃ p z, W.mem p (s 2) ∧ z = W.ordered (s 0) (s 1) ∧ W.atPair (s 3) z p)
    (by sets16410)
  refine ⟨E,?_⟩
  intro a b ma mb
  rw [ev.2 _ _ ((bc.mem _ _).mpr ma) ((bc.mem _ _).mpr mb),g₀.name_eq]
  change (∃ p z, W.mem p H₁ ∧ z = W.ordered (ι a) (ι b) ∧ W.atPair (ι L) z p) ↔ _
  rw [← bc.ordered]
  have lm (p) (mp : p ∈ G₀) : W.atPair (ι L) (ι (V.ordered a b)) (ι p) ↔ Forcing.Matches O p a b := by
    have hp := g₀.valid _ mp
    rw [bc.edge,rd.2 _ _ ((product_entry sq _ _).mpr ⟨ma,mb⟩) ((P.valid _).mpr hp)]
    constructor
    · rintro ⟨u,v,e,k⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
      exact (match_iff P hp).mp k
    exact fun k => ⟨a,b,rfl,(match_iff P hp).mpr k⟩
  constructor
  · rintro ⟨u,_,mu,rfl,r⟩
    obtain ⟨p,m,rfl⟩ := (inside _).mp mu
    exact ⟨p,m,(lm _ m).mp r⟩
  rintro ⟨p,m,r⟩
  exact ⟨_,_,(inside _).mpr ⟨p,m,rfl⟩,rfl,(lm _ m).mpr r⟩

end
end IU11121.Spectra.FreshRows
