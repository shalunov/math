import IU11121RowsDefaultChoice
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

def Request (V : ZFCModel.{0}) (E j e k f v y : V.obj) :=
  ∃ w a b t, V.atPair f a w ∧ V.atPair w k y ∧ Forcing.Prefix V.toSets w k t ∧
    V.atPair e v t ∧ Forcing.Prefix V.toSets v j b ∧ V.atPair E b a

def Requests (V : ZFCModel.{0}) (E j e k f R : V.obj) :=
  ∀ v y, V.atPair R v y ↔ Request V E j e k f v y

theorem requestsD (V : ZFCModel.{0}) (E j e k f R : Nat) :
    V.D (fun z => Requests V (z E) (z j) (z e) (z k) (z f) (z R)) := by
  unfold Requests Request
  repeat' first | apply prefixD | apply D.atPair | apply D.some | apply D.both |
    apply D.every | apply D.iff

theorem requests_exist (d : MeasuredIteration V Z J)
    (P : Presentation (d.stages k).forcing) (mf : V.Map f A B)
    (valid : ∀ w, V.mem w B → d.order.valid w) (j E : V.obj) :
    ∃ R, Requests V E j P.edges k f R := by
  obtain ⟨R,h⟩ := V.relate P.carrier d.names (push E (push j (push P.edges (push k (V.env f)))))
    (fun z => Request V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (by
      unfold Request
      repeat' first | apply prefixD | apply D.atPair | apply D.some | apply D.both)
  refine ⟨R,?_⟩
  intro v y
  constructor
  · intro m
    obtain ⟨x,u,mx,mu,eq⟩ := h.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact (h.2 _ _ mx mu).mp m
  intro req
  have arg := req
  obtain ⟨w,a,b,t,aw,wy,_,vt,_⟩ := arg
  have mw := (mf.2 _ (pair_domain mf aw).1).1
  rw [map_at mf aw] at mw
  exact (h.2 _ _ ((P.valid _).mpr ((P.edge _ _).mp vt).1) ((valid _ mw).2 _ _ wy)).mpr req

theorem prefix_descends [Countable V.obj] (d : MeasuredIteration V Z J)
    (mj : V.mem j J) (mk : V.mem k J) (sub : V.sub j k)
    (le : Forcing.Refines (d.stages k).forcing s v)
    (pr : Forcing.Prefix V.toSets s j u) (pv : Forcing.Prefix V.toSets v j b) :
    Forcing.Refines (d.stages j).forcing u b := by
  obtain ⟨H,X,c,e,a,r,row⟩ := d.run.records k mk
  obtain ⟨vs,vv,ex⟩ := ((d.coherent mk row).2 _ _).mp le
  by_cases eq : j = k
  · subst j
    have ss : Supported V k s := vs.1.1
    have sv : Supported V k v := vv.1.1
    rw [unique_prefix V.laws pr ss.full,unique_prefix V.laws pv sv.full]
    exact le
  rcases d.ord.2.2 _ _ mj mk with h|jk|kj
  · exact (eq h).elim
  · exact (ex.2 _ jk u b pr pv).1
  exact (not_self V _ (sub _ kj)).elim

end
end IU11121.Spectra.FreshRows
