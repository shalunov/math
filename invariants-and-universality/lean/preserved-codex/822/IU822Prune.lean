import IU822Tree
import IU822Bans

/-!
Prune the open envelopes at the nodes of the measure game. A valid
finite code retains a clopen subset of the possible continuations and
leaves only a small open remainder. Selecting the least such code lets
replacement collect the remainders inside the model.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb CodeChoice MeasureLimits
universe u
variable {M : Type u} [L.Structure M]

namespace Pruning

def residual (G k W E : M) : Prop :=
  ∃ U, app G k U ∧ sub W U ∧ ∀ x, mem x E ↔ mem x U ∧ ¬mem x W

def small (μ B k E : M) : Prop :=
  ∃ b y, app B k b ∧ app μ E y ∧ sub y b

def usable (s G μ B k q E : M) : Prop :=
  nat q ∧ small μ B k E ∧ ∃ W, banCode q W ∧ residual G k W E ∧
    ∀ r, mem r W → possibleAt s G k r

def valid (s G μ B k q : M) : Prop := ∃ E, usable s G μ B k q E

def selected (s G μ B k E : M) : Prop :=
  ∃ q, usable s G μ B k q E ∧ ∀ p, mem p q → ¬valid s G μ B k p

theorem dresidual {α : Type} (G k W E : α) :
    Expressible (M := M) (fun v => residual (v G) (v k) (v W) (v E)) :=
  dex (dand (dapp (.inl G) (.inl k) (.inr ()))
    (dand (dsub (.inl W) (.inr ())) (dall (diff (dmem (.inr ()) (.inl (.inl E)))
      (dand (dmem (.inr ()) (.inl (.inr ()))) (dnot (dmem (.inr ()) (.inl (.inl W)))))))))

theorem dsmall {α : Type} (μ B k E : α) :
    Expressible (M := M) (fun v => small (v μ) (v B) (v k) (v E)) :=
  dex (dex (dand (dapp (.inl (.inl B)) (.inl (.inl k)) (.inl (.inr ())))
    (dand (dapp (.inl (.inl μ)) (.inl (.inl E)) (.inr ()))
      (dsub (.inr ()) (.inl (.inr ()))))))

theorem dusable {α : Type} (s G μ B k q E : α) :
    Expressible (M := M) (fun v => usable (v s) (v G) (v μ) (v B) (v k) (v q) (v E)) :=
  dand (dnat q) (dand (dsmall μ B k E) (dex (dand (dbanCode (.inl q) (.inr ()))
    (dand (dresidual (.inl G) (.inl k) (.inr ()) (.inl E))
      (dall (dimp (dmem (.inr ()) (.inl (.inr ())))
        (dpossibleAt (.inl (.inl s)) (.inl (.inl G)) (.inl (.inl k)) (.inr ()))))))))

theorem dvalid {α : Type} (s G μ B k q : α) :
    Expressible (M := M) (fun v => valid (v s) (v G) (v μ) (v B) (v k) (v q)) :=
  dex (dusable (.inl s) (.inl G) (.inl μ) (.inl B) (.inl k) (.inl q) (.inr ()))

theorem dselected {α : Type} (s G μ B k E : α) :
    Expressible (M := M) (fun v => selected (v s) (v G) (v μ) (v B) (v k) (v E)) :=
  dex (dand (dusable (.inl s) (.inl G) (.inl μ) (.inl B) (.inl k) (.inr ()) (.inl E))
    (dall (dimp (dmem (.inr ()) (.inl (.inr ())))
      (dnot (dvalid (.inl (.inl s)) (.inl (.inl G)) (.inl (.inl μ))
        (.inl (.inl B)) (.inl (.inl k)) (.inr ()))))))

theorem dentry {α : Type} (s G μ B k p : α) :
    Expressible (M := M) (fun v =>
      ∃ E, orderedPair (v p) (v k) E ∧ selected (v s) (v G) (v μ) (v B) (v k) E) :=
  dex (dand (dorderedPair (.inl p) (.inl k) (.inr ()))
    (dselected (.inl s) (.inl G) (.inl μ) (.inl B) (.inl k) (.inr ())))

theorem selected.unique (h : M ⊨ zf) {s G μ B k E E' Z : M}
    (hg : sequenceIn G Z) (he : selected s G μ B k E) (he' : selected s G μ B k E') :
    E = E' := by
  obtain ⟨p, hp, hmin⟩ := he
  obtain ⟨q, hq, hmin'⟩ := he'
  have ep : p = q := by
    rcases Maximal.comparable h hp.1 hq.1 with (hlt | heq) | hgt
    · exact (hmin' p hlt ⟨E, hp⟩).elim
    · exact heq
    · exact (hmin q hgt ⟨E', hq⟩).elim
  subst q
  obtain ⟨_, _, W, hw, ⟨U, hu, _, hd⟩, _⟩ := hp
  obtain ⟨_, _, W', hw', ⟨U', hu', _, hd'⟩, _⟩ := hq
  obtain ⟨_, _, gg⟩ := hg
  have ew := hw'.unique h hw
  have eu := app_unique gg hu' hu
  subst W' U'
  exact zf_extensionality h E E' fun r => (hd r).trans (hd' r).symm

theorem choose (h : M ⊨ zf) {s G μ B k Z : M} (hg : sequenceIn G Z)
    (hex : ∃ q, valid s G μ B k q) : ∃! E, selected s G μ B k E := by
  obtain ⟨w, hw⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₁ L {q | valid s G μ B k q} :=
    parameters (M := M) (n := 5) (k := 1)
      (dvalid (α := Fin 5 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inl 4)
        (.inr 0)) ![s,G,μ,B,k]
  obtain ⟨T, hT⟩ := zf_separation h w hd
  have hm {q : M} (hq : valid s G μ B k q) : mem q T := by
    obtain ⟨E, he⟩ := hq
    exact (hT q).mpr ⟨(hw.mem_iff q).mpr he.1, E, he⟩
  obtain ⟨p, hp⟩ := hex
  obtain ⟨q, hq, hmin⟩ := zf_foundation h T ⟨p, hm hp⟩
  obtain ⟨E, he⟩ := ((hT q).mp hq).2
  have hs : selected s G μ B k E := ⟨q, he, fun i hi hh => hmin i hi (hm hh)⟩
  exact ⟨E, hs, fun _ he' => selected.unique h hg he' hs⟩

theorem selected.budget {s G μ B k E b Y : M} (hb : sequenceIn B Y)
    (he : selected s G μ B k E) (ha : app B k b) : ∃ y, app μ E y ∧ sub y b := by
  obtain ⟨_, ⟨_, ⟨b', y, ha', hy, hs⟩, _⟩, _⟩ := he
  obtain ⟨_, _, gb⟩ := hb
  exact ⟨y, hy, app_unique gb ha' ha ▸ hs⟩

theorem selected.cover {s G μ B k E U Z : M} (hg : sequenceIn G Z)
    (he : selected s G μ B k E) (ha : app G k U) :
    ∃ W, closedCantor W ∧ sub W U ∧ (∀ r, mem r E ↔ mem r U ∧ ¬mem r W) ∧
      ∀ r, mem r W → possibleAt s G k r := by
  obtain ⟨_, ⟨_, _, W, hw, ⟨U', hu', hsub, hd⟩, hfit⟩, _⟩ := he
  obtain ⟨_, _, gg⟩ := hg
  have eu := app_unique gg hu' ha
  subst U'
  exact ⟨W, hw.2.1, hsub, hd, hfit⟩

theorem selected.isOpen (h : M ⊨ zf) {s G μ B k E : M}
    (henv : enveloped s G) (hk : nat k) (he : selected s G μ B k E) : openCantor E := by
  obtain ⟨_, ⟨_, _, W, hw, ⟨U, hu, _, hd⟩, _⟩, _⟩ := he
  have hopen := (henv k U hk hu).1
  refine ⟨fun x hx => hopen.1 x ((hd x).mp hx).1, fun x hx => ?_⟩
  obtain ⟨hxu, hxw⟩ := (hd x).mp hx
  obtain ⟨i, hi, hi'⟩ := hopen.2 x hxu
  obtain ⟨j, hj, hj'⟩ := hw.2.1.2 x (hopen.1 x hxu) hxw
  obtain ⟨l, hl, hil, hjl⟩ := DenseChoice.above h hi hj
  exact ⟨l, hl, fun r hr ha => (hd r).mpr
    ⟨hi' r hr (agrees_shorten ha (hl.transitive h i · hil)),
      hj' r hr (agrees_shorten ha (hl.transitive h j · hjl))⟩⟩

end Pruning

theorem zf_prune (h : M ⊨ zf) {μ s F D G Z B Y : M} (hm : borelProbability μ)
    (hf : sequenceIn F D) (hg : sequenceIn G Z) (hb : sequenceIn B Y)
    (hx : ∀ k X, nat k → app F k X → inputsAt s k X)
    (hcut : ∀ k b, nat k → app B k b → unitCut b ∧ ¬zero b)
    (hl : ∀ k X b U, nat k → app F k X → app B k b → app G k U → lowCover μ X b U) :
    ∃ J T, sequenceIn J T ∧
      (∀ k E b, nat k → app J k E → app B k b → ∃ y, app μ E y ∧ sub y b) ∧
      (∀ k E, nat k → app J k E → openCantor E) ∧
      ∀ k E U, nat k → app J k E → app G k U →
        ∃ W, closedCantor W ∧ sub W U ∧ (∀ r, mem r E ↔ mem r U ∧ ¬mem r W) ∧
          ∀ r, mem r W → possibleAt s G k r := by
  have henv : enveloped s G := by
    intro k U hk hu
    obtain ⟨X, hX⟩ := MeasureLimits.read hf hk
    obtain ⟨b, ha⟩ := MeasureLimits.read hb hk
    have hc := (hl k X b U hk hX ha hu).1
    exact ⟨hc.1, fun r hr => hc.2.2 r ((hx k X hk hX r).mpr hr)⟩
  have hex : ∀ k, nat k → ∃ q, Pruning.valid s G μ B k q := by
    intro k hk
    obtain ⟨X, hX⟩ := MeasureLimits.read hf hk
    obtain ⟨b, ha⟩ := MeasureLimits.read hb hk
    obtain ⟨U, hu⟩ := MeasureLimits.read hg hk
    obtain ⟨V, hv, hopen, hrep⟩ := zf_branching h hg henv k
    have hsub : sub X V := fun r hr => hrep r ((hx k X hk hX r).mp hr)
    obtain ⟨W, q, E, y, hq, hw, hwu, hwv, hd, hy, hs⟩ :=
      (hl k X b U hk hX ha hu).refine h hm (hcut k b hk ha).1 hopen hsub
    exact ⟨q, E, hq, ⟨b, y, ha, hy, hs⟩, W, hw, ⟨U, hu, hwu, hd⟩,
      fun r hr => (hv r).mp (hwv r hr)⟩
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨T, hT, _⟩ := zf_borelFamily h
  have hd : (Set.univ : Set M).Definable₂ L
      {p | ∃ E, orderedPair p.2 p.1 E ∧ Pruning.selected s G μ B p.1 E} :=
    parameters (M := M) (n := 4) (k := 2)
      (Pruning.dentry (α := Fin 4 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inl 3)
        (.inr 0) (.inr 1)) ![s,G,μ,B]
  obtain ⟨J, gj, ej⟩ := replaceGraph h w T (Pruning.selected s G μ B) hd
    (fun k hk => Pruning.choose h hg (hex k ((hw.mem_iff k).mp hk)))
    (fun k E hk he =>
      (hT.2 E).mpr ((he.isOpen h henv ((hw.mem_iff k).mp hk)).borel h))
  have hsel (k E : M) (hk : nat k) (ha : app J k E) : Pruning.selected s G μ B k E :=
    (ej k E ((hw.mem_iff k).mpr hk)).mp ha
  exact ⟨J, T, ⟨w, hw, gj⟩, fun k E _ hk ha => (hsel k E hk ha).budget hb,
    fun k E hk ha => (hsel k E hk ha).isOpen h henv hk,
    fun k E _ hk ha => (hsel k E hk ha).cover hg⟩

end IU822Internal
