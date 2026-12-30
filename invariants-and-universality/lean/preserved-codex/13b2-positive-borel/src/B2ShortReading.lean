import B2ShortCanonical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

structure shortReading (V : ZFCModel.{0}) (B γ X H j U L K E D Q : V.obj) : Prop where
  fr : sharpEMCutFrame V (V.adjoin B γ) j U L K E D
  full : ∀ a, V.mem a E ↔ V.Map a V.omega U
  words : ∃ Fixed Key Words Z α Stock, V.sub Z U ∧
    SharpEMMount V X H (V.succ γ) (V.adjoin B γ) Fixed Key Words Z α Stock ∧
    V.Rel K Words Q (fun c w => V.atPair D c (V.app α w))

theorem shortModel.reading {G : SharpEMDecoder V} (r : shortModel G B γ X H j U L T Q)
    (o : V.Ordinal j) : ∃ E D, shortReading V B γ X H j U L G.C E D Q := by
  obtain ⟨_,C,E,D,f,w⟩ := sharp_actual_em_cut_frame o r.cut
  have fr : sharpEMCutFrame V (V.adjoin B γ) j U L C E D := ⟨⟨o,r.canonical.1⟩,f.2⟩
  obtain ⟨e,a⟩ := r.reads fr
  subst C
  exact ⟨E,D,fr,w,a⟩

def wordAlong (V : ZFCModel.{0}) (B γ X H w a : V.obj) :=
  ∀ n, V.mem n V.omega →
    (∃ x, (V.mem x (V.succ (V.succ γ)) ∨ x = V.adjoin B γ) ∧
      V.app w n = V.ordered (V.succ V.empty) x ∧ V.app a n = x) ∨
    ∃ i, V.mem i X ∧ V.app w n = V.ordered V.empty i ∧ V.app a n = V.app H i

theorem shortReading.decode (r : shortReading V B γ X H j U L K E D Q)
    (word : ∀ n, V.mem n V.omega →
      (∃ x, (V.mem x (V.succ (V.succ γ)) ∨ x = V.adjoin B γ) ∧ V.app w n = V.ordered (V.succ V.empty) x) ∨
        ∃ i, V.mem i X ∧ V.app w n = V.ordered V.empty i)
    (map : V.Map w V.omega W) :
    ∃ a, V.mem a E ∧ wordAlong V B γ X H w a ∧
      ∀ c, V.mem c K → (V.atPair Q c w ↔ V.atPair D c a) := by
  obtain ⟨F,k,Y,Z,α,N,s,m,t⟩ := r.words
  have y : V.mem w Y := by
    apply (m.words _).mpr
    refine ⟨map.1,fun n l => ⟨(m.key _).mpr ?_,(map.2 _ l).2⟩⟩
    rcases word n l with ⟨x,v,e⟩|⟨i,v,e⟩
    · exact .inr ⟨x,(m.names _).mpr v,e⟩
    exact .inl ⟨i,v,e⟩
  have h := (m.full _).mpr ⟨w,y,rfl⟩
  refine ⟨_,(r.full _).mpr ⟨h.1,fun _ v => ⟨s _ (h.2 _ v).1,(h.2 _ v).2⟩⟩,?_,
    fun _ v => t.2 _ _ v y⟩
  intro n l
  rcases word n l with ⟨x,v,e⟩|⟨i,v,e⟩
  · exact .inl ⟨x,v,e,m.fix _ _ _ y l ((m.names _).mpr v) (e ▸ (map.2 _ l).2)⟩
  exact .inr ⟨i,v,e,m.mov _ _ _ y l v (e ▸ (map.2 _ l).2)⟩

end IU13B2.Dyadic.InternalTree.Loom
