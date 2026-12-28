import IU11121RowsTally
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

theorem tag_projection (mf : V.Map f X I) (pr : V.Product X C Y) :
    ∃ g, V.Map g Y I ∧ ∀ i S T, CountPart V f i S → CountPart V g i T → V.Product S C T := by
  obtain ⟨R,rr⟩ := V.relate Y I (push f (push X (V.env C)))
    (fun z => ∃ x c, V.mem x (z 3) ∧ V.mem c (z 4) ∧ z 0 = V.ordered x c ∧
      V.atPair (z 2) x (z 1)) (by sets16410)
  obtain ⟨g,mg,ev⟩ := select rr (by
    intro y my
    obtain ⟨x,c,mx,mc,e⟩ := (pr _).mp my
    exact ⟨_,(mf.2 _ mx).1,x,c,mx,mc,e,(mf.2 _ mx).2⟩)
  refine ⟨g,mg,?_⟩
  intro i S T hs ht y
  rw [ht]
  constructor
  · intro m
    obtain ⟨x,c,mx,mc,e,fx⟩ := ev _ (pair_domain mg m).1
    exact ⟨x,c,(hs _).mpr (map_at mg m ▸ (show V.atPair f x (V.app g y) from fx)),mc,e⟩
  rintro ⟨x,c,mx,mc,rfl⟩
  have my := (pr _).mpr ⟨x,c,part_sub mf hs _ mx,mc,rfl⟩
  obtain ⟨u,v,_,_,e,fx⟩ := ev _ my
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (show V.ordered x c = V.ordered u v from e)
  have eq := (map_at mf fx).symm.trans (map_at mf ((hs _).mp mx))
  exact (show V.app g (V.ordered x c) = i from eq) ▸ (mg.2 _ my).2

theorem tally_tag (a : Tally V I a₀ α) (fc : FiniteSet V C) :
    ∃ Y g X, V.Product X C Y ∧ FiniteSet V Y ∧ V.Map g Y I ∧ number V Y = α * number V C ∧
      ∀ i S, V.mem i I → CountPart V g i S → number V S = a₀ i * number V C := by
  obtain ⟨X,f,fx,mf,rfl,fa⟩ := a
  obtain ⟨Y,pr⟩ := V.cartesian X C
  obtain ⟨g,mg,part⟩ := tag_projection mf pr
  refine ⟨Y,g,X,pr,finite_prod fx fc pr,mg,prod_count fx fc pr,?_⟩
  intro i T mi ht
  obtain ⟨S,hs⟩ := part_exists mf i
  rw [prod_count (fin_sub fx (part_sub mf hs)) fc (part _ _ _ hs ht),fa _ _ mi hs]

theorem tally_scale (a : Tally V I a₀ α) (d : Iℕ V) :
    Tally V I (fun i => a₀ i * d) (α*d) := by
  obtain ⟨Y,g,_,_,fy,mg,e,h⟩ := tally_tag a d.finite
  rw [number_val] at e
  exact ⟨Y,g,fy,mg,e,fun _ _ m s => (h _ _ m s).trans (by rw [number_val])⟩

theorem tally_const (fi : FiniteSet V I) (d : Iℕ V) :
    Tally V I (fun _ => d) (number V I * d) := by
  obtain ⟨R,rr⟩ := V.relate I I (V.env I) (fun z => z 1 = z 0) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (fun x mx => ⟨_,mx,rfl⟩)
  have one : Tally V I (fun _ => 1) (number V I) := by
    refine ⟨I,f,fi,mf,rfl,?_⟩
    intro i S mi hs
    have e : S = V.singleton i := by
      apply V.laws.ext
      intro x
      rw [hs,singleton_iff V.laws]
      refine ⟨fun fx => (show V.app f x = x from ev _ (pair_domain mf fx).1).symm.trans
        (map_at mf fx),?_⟩
      rintro rfl
      have h := (mf.2 _ mi).2
      rw [show V.app f x = x from ev _ mi] at h
      exact h
    rw [e,singleton_count]
  simpa only [one_mul] using tally_scale one d

end
end IU11121.Spectra.FreshRows
