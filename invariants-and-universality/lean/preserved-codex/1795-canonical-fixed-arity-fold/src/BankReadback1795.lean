import ArgumentBijection1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n P ord W r Z f h t arg g y : S.{u}} {keys : List S.{u}}

/-- Transport the original decoder application without constructing a new
decoder list. The answer set and argument bijection are both in V. -/
structure BankAgreement (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    (keys : List S.{u}) (n P ord J source rules W r Z f : S.{u}) : Prop where
  positions : Positions V N n P ord keys
  args : Arguments V n P K ord source Z f
  labels : ∀ t ∈ source, ∀ arg ∈ Z, pairSet t arg ∈ f →
    ∀ i l, pairSet i l ∈ ord → ∀ b, pairSet l b ∈ t ↔ pairSet i b ∈ arg
  bits : ∀ h ∈ J, ∀ t ∈ source, ∀ arg ∈ Z, pairSet t arg ∈ f →
    ∀ k ∈ O, RawBit H C N n P ord h arg k ↔ H.read C keys h t k
  apply : ∀ h ∈ J, ∀ g ∈ rules, pairSet h g ∈ W →
    ∀ t ∈ source, ∀ arg ∈ Z, pairSet t arg ∈ f → ∀ y ∈ Rl,
      pairSet (request n P ord h arg) y ∈ r ↔ pairSet t y ∈ g
  zero : ∀ h ∈ J, ∀ t ∈ source, ∀ arg ∈ Z, pairSet t arg ∈ f →
    ∀ y ∈ Rl, pairSet (request n P ord h arg) y ∈ r →
      ¬H.compatible C keys h t → ∀ z, z ∉ y

theorem bankAgreement {source rules : S.{u}} (c : Frame V m)
    (down : ∀ n ∈ O, Normalize.sub n O) (hj : J ∈ V) (hp : P ∈ V)
    (q : Positions V N n P ord keys) (a : Arguments V n P K ord source Z f)
    (bank : H.Bank C keys J source rules W) (ans : Answers H C N P J r) :
    BankAgreement H C N keys n P ord J source rules W r Z f := by
  have ft (t) (ht : t ∈ source) := (a.sourceSpec _ (c.down a.sourceIn ht)).mp ht
  have fg (b) (hb : b ∈ Z) := (a.targetSpec _ (c.down a.targetIn hb)).mp hb
  have app (h) (hh : h ∈ J) (t) (ht : t ∈ source) (b) (hb : b ∈ Z)
      (e : pairSet t b ∈ f) (y) (hy : y ∈ Rl) :=
    ans.output c down hj q hp (fun _ u => u) hh (c.down a.sourceIn ht)
      (ft t ht) (c.down a.targetIn hb) (fg b hb) ((a.read _ ht _ hb).mp e) hy
  refine ⟨q,a,?_,?_,?_,?_⟩
  · intro t ht b hb e i l u z
    exact application q.order (ft _ ht) (fg _ hb) ((a.read _ ht _ hb).mp e) u
  · intro h hh t ht b hb e k hk
    exact rawBitIff c down q hp (c.down hj hh) (c.down a.sourceIn ht)
      (ft _ ht) (fg _ hb) ((a.read _ ht _ hb).mp e) hk
  · intro h hh g hg edge t ht b hb e y hy
    exact (app h hh t ht b hb e y hy).trans
      (((bank.decoder _ hh _ hg edge).2 _ ht _ hy).symm)
  intro h hh t ht b hb e y hy out
  exact H.incompatible C c hy ((app h hh t ht b hb e y hy).mp out)

variable {I : Type u} [Nontrivial I] [Fintype I] {X : I → Type u}
  {v : View M X κ} {clock : Clock (segment M ℵ₀)}
  {k : ℕ} {p : Fin k ≃ I} {F : S.{u}}

/-- At an original tuple the transported input uses the labels of the
actual omitted-coordinate slots, in the order p. -/
theorem slotLabels (c : Frame V m) (hk : segment M κ ∈ V)
    (d : DomainsIn V θ v) (q : Positions V clock n (axisSet M I) ord (orderKeys M p))
    (a : Arguments V n (axisSet M I) (segment M κ) ord v.args Z f)
    (hf : F ∈ V) (fn : SetFunction (axisSet M (TaggedFace X)) (segment M κ) F)
    (x : Tuple (Axes X M)) :
    ∃ t ∈ v.args, ∃ arg ∈ Z, pairSet t arg ∈ f ∧ Hosts.linked X M κ F t (forget X x) ∧
      ∀ i : Fin k, ∀ b, pairSet (slot X M x (p i)) b ∈ F ↔
        pairSet (clock.tick i.val) b ∈ arg := by
  obtain ⟨t,ht,h⟩ := d.input c hk hf fn x
  obtain ⟨arg,ha,e⟩ := (a.bij.1.1.2 _ ht).1
  have ft := (a.sourceSpec _ (c.down a.sourceIn ht)).mp ht
  have fg := (a.targetSpec _ (c.down a.targetIn ha)).mp ha
  refine ⟨_,ht,_,ha,e,h,fun i b => ?_⟩
  rw [← labelAtKey q ft fg ((a.read _ ht _ ha).mp e) i b]
  obtain ⟨w,_,u,z⟩ := h (p i)
  exact ⟨fun r => (PSet.Mem.congr_left (pairSet_congr (.refl _) (unique fn u r))).mp z,
    fun r => (PSet.Mem.congr_left (pairSet_congr (.refl _) (unique ft z r))).mp u⟩

end IU1795.Ordinary.Canonical
end
