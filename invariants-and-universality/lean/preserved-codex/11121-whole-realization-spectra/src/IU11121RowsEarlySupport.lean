import IU11121RowsPrefixRealTag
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

def ShortAt (V : ZFCModel.{0}) (p b : V.obj) :=
  ∀ i x, V.atPair p i x → V.mem i b

theorem shortD (V : ZFCModel.{0}) (p b : Nat) :
    V.D (fun z => ShortAt V (z p) (z b)) := by
  unfold ShortAt
  repeat' first | apply D.atom | apply D.atPair | apply D.every | apply D.imp

theorem common_short {it : MeasuredIteration V Z V.omegaTwo} (sm : V.AtMost H V.omegaOne)
    (val : ∀ p, V.mem p H → it.order.valid p) :
    ∃ b, V.mem b V.omegaTwo ∧ ∀ p, V.mem p H → ShortAt V p b := by
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨R,rd⟩ := V.relate H V.omegaTwo (V.env V.omega)
    (fun z => ShortAt V (z 0) (z 1)) (by apply shortD)
  obtain ⟨f,mf,ev⟩ := select rd (by
    intro p m
    obtain ⟨S,Y,sub,s,mp⟩ := (show Supported V V.omegaTwo p from (val _ m).1.1)
    obtain ⟨b,mb,k⟩ := bounded_part one V.laws.omegaTwo_spec sub
      (ZFCModel.trans s (small_omega one))
    exact ⟨b,mb,fun _ _ t => k _ (pair_domain mp t).1⟩)
  obtain ⟨b,m,h⟩ := bounded_next one V.laws.omegaTwo_spec sm mf
  exact ⟨b,m,fun _ a _ _ t => (ord_mem V.laws.omegaTwo_spec.1.1 m).1 _ (h _ a) _ (ev _ a _ _ t)⟩

def EarlierTest (V : ZFCModel.{0}) (e D b : V.obj) :=
  ∀ p, V.mem p D → ∃ u v, V.mem u D ∧ ShortAt V u b ∧ V.atPair e v p ∧ V.atPair e v u

theorem earlierD (V : ZFCModel.{0}) (e a b : Nat) :
    V.D (fun z => EarlierTest V (z e) (z a) (z b)) := by
  unfold EarlierTest
  repeat' first | apply shortD | apply D.atPair | apply D.atom | apply D.imp |
    apply D.every | apply D.both | apply D.some

theorem EarlierTest.enlarge (early : EarlierTest V e D b) (sub : V.sub b a) :
    EarlierTest V e D a := by
  intro p m
  obtain ⟨u,v,h,s,k,l⟩ := early p m
  exact ⟨u,v,h,fun _ _ t => sub _ (s _ _ t),k,l⟩

theorem EarlierTest.hit (P : Presentation O) (early : EarlierTest V P.edges D b)
    (down : ∀ x y, V.mem x D → Forcing.Refines O y x → V.mem y D)
    (gen : Generic O G₀) (gp : p ∈ G₀) (mp : V.mem p D) :
    ∃ u ∈ G₀, V.mem u D ∧ ShortAt V u b := by
  obtain ⟨X,rd⟩ := V.cut P.carrier (push D (push P.edges (V.env b)))
    (fun z => ∃ u, V.mem u (z 1) ∧ ShortAt V u (z 3) ∧ V.atPair (z 2) (z 0) u)
    (by repeat' first | apply shortD | apply ZFCModel.D.atPair | apply ZFCModel.D.atom |
          apply ZFCModel.D.some | apply ZFCModel.D.both)
  obtain ⟨v,gv,m⟩ := meet_below (D:=X) gen gp (by
    intro q qp
    obtain ⟨u,v,mu,h,k,l⟩ := early _ (down _ _ mp qp)
    have vq := (P.edge _ _).mp k
    exact ⟨v,vq,(rd _).mpr ⟨(P.valid _).mpr vq.1,u,mu,h,l⟩⟩)
  obtain ⟨_,u,mu,h,vu⟩ := (rd _).mp m
  exact ⟨u,gen.weaker _ gv _ ((P.edge _ _).mp vu),mu,h⟩

end
end IU11121.Spectra.FreshRows
