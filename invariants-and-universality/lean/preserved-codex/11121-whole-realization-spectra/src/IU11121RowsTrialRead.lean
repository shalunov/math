import IU11121RowsStemRead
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

variable {p₄ : W.obj}

variable (row : RowRead pt K X b c g μ C E A h S U i p₄)
include row

theorem RowRead.reaches (mn : V.mem n V.omega) :
    ReadsAt pt (fun z => Reaches V (V.app (V.app h i) z) (V.app (V.app A i) n) z)
      (Reaches W p₄ (ι (V.app (V.app A i) n)) H₁) := by
  let r := V.app h i
  let t := V.app (V.app A i) n
  have q : Question V X V.omega (fun j z => HasLevel V (V.app r z) t z j) :=
    V.relate V.omega X (push r (V.env t)) (fun e =>
      HasLevel V (V.app (e 2) (e 1)) (e 3) (e 1) (e 0))
      (by unfold HasLevel Forcing.Dom;solveRead11121 row.ctx.std)
  refine (row.ctx.all (r₃:=fun j => HasLevel W p₄ (ι t) H₁ (ι j)) q
    (row.windows.reach i row.active n mn) (fun _ k => row.level mn k)).congr
      (fun _ _ => Iff.rfl) ?_
  constructor
  · intro k j m
    obtain ⟨j,mj,rfl⟩ := pt.bc.naturals m
    exact k _ mj
  exact fun k j m => k _ ((pt.bc.nat _).mpr m)

theorem RowRead.pick (mf : V.Map (V.app A i) V.omega D) (mn : V.mem n V.omega) :
    ReadsAt pt (fun z => PickTrial V (V.app (V.app h i) z) (V.app A i) z n)
      (PickTrial W p₄ (ι (V.app A i)) H₁ (ι n)) := by
  let r := V.app h i
  let t := V.app A i
  have q : Question V X n (fun m z => Reaches V (V.app r z) (V.app t m) z) :=
    V.relate n X (push r (V.env t)) (fun e =>
      Reaches V (V.app (e 2) (e 1)) (V.app (e 3) (e 0)) (e 1))
      (by solveRead11121 row.ctx.std)
  have skips := row.ctx.all (r₃:=fun m => ¬Reaches W p₄ (ι (V.app t m)) H₁) q.neg
    (row.windows.skip i row.active n mn) (fun _ k => (row.reaches (V.omega_ord.1 _ mn _ k)).neg)
  refine ((ReadsAt.const pt (V.mem n V.omega)).and ((row.reaches mn).and skips)).congr
    (fun _ _ => Iff.rfl) ?_
  unfold PickTrial
  rw [pt.bc.app mf mn]
  refine and_congr (pt.bc.nat _).symm (and_congr Iff.rfl ?_)
  constructor
  · intro a m k
    obtain ⟨m,mm,rfl⟩ := (pt.bc.members _ _).mp k
    rw [pt.bc.app mf (V.omega_ord.1 _ mn _ mm)]
    exact a m mm
  intro a m k
  rw [← pt.bc.app mf (V.omega_ord.1 _ mn _ k)]
  exact a _ ((pt.bc.mem _ _).mpr k)

theorem RowRead.digit (mf : V.Map (V.app A i) V.omega D) (ma : V.mem a U) :
    ReadsAt pt (fun z => ReadDigit V (V.app (V.app h i) z) (V.app A i) z a)
      (ReadDigit W p₄ (ι (V.app A i)) H₁ (ι a)) := by
  let r := V.app h i
  let t := V.app A i
  have q : Question V X V.omega (fun n z => PickTrial V (V.app r z) t z n ∧
      HasDigit V (V.app r z) (V.app t n) z a) :=
    V.relate V.omega X (push r (push t (V.env a))) (fun e =>
      PickTrial V (V.app (e 2) (e 1)) (e 3) (e 1) (e 0) ∧
      HasDigit V (V.app (e 2) (e 1)) (V.app (e 3) (e 0)) (e 1) (e 4))
      (by unfold HasDigit Forcing.Dom;solveRead11121 row.ctx.std)
  have spec (z) : ReadDigit V (V.app r z) t z a ↔ ∃ n, V.mem n V.omega ∧
      PickTrial V (V.app r z) t z n ∧ HasDigit V (V.app r z) (V.app t n) z a :=
    ⟨fun ⟨n,s,p,k⟩ => ⟨n,p.1,p,s,k⟩,fun ⟨n,_,p,s,k⟩ => ⟨n,s,p,k⟩⟩
  have w := (row.windows.read _ row.active _ ma).congr (fun z _ => spec z)
  refine (row.ctx.some (r₃:=fun n => PickTrial W p₄ (ι t) H₁ (ι n) ∧
    HasDigit W p₄ (ι (V.app t n)) H₁ (ι a)) q w
      (fun _ k => (row.pick mf k).and (row.has_digit k ma))).congr
        (fun _ _ => (spec _).symm) ?_
  constructor
  · rintro ⟨n,m,p,s,k⟩
    refine ⟨_,s,p,?_⟩
    rw [pt.bc.app mf m]
    exact k
  rintro ⟨n,s,p,k⟩
  obtain ⟨n,m,rfl⟩ := pt.bc.naturals p.1
  rw [pt.bc.app mf m] at k
  exact ⟨n,m,p,s,k⟩

theorem RowRead.entire (mf : V.Map (V.app A i) V.omega D) (sub : V.sub x U)
    (w : OnWindow V J H
      (fun z => ∀ a, V.mem a x → ReadDigit V (V.app (V.app h i) z) (V.app A i) z a)) :
    ReadsAt pt (fun z => ∀ a, V.mem a x →
      ReadDigit V (V.app (V.app h i) z) (V.app A i) z a)
      (∀ a, W.mem a (ι x) → ReadDigit W p₄ (ι (V.app A i)) H₁ a) := by
  have q : Question V X x (fun a z => ReadDigit V (V.app (V.app h i) z) (V.app A i) z a) :=
    V.relate x X (push (V.app h i) (V.env (V.app A i))) (fun e =>
      ReadDigit V (V.app (e 2) (e 1)) (e 3) (e 1) (e 0)) (by solveRead11121 row.ctx.std)
  refine (row.ctx.all (r₃:=fun a => ReadDigit W p₄ (ι (V.app A i)) H₁ (ι a)) q w
    (fun _ k => row.digit mf (sub _ k))).congr (fun _ _ => Iff.rfl) ?_
  constructor
  · intro k a ma
    obtain ⟨a,m,rfl⟩ := (pt.bc.members _ _).mp ma
    exact k _ m
  exact fun k _ m => k _ ((pt.bc.mem _ _).mpr m)

end
end IU11121.Spectra.FreshRows
