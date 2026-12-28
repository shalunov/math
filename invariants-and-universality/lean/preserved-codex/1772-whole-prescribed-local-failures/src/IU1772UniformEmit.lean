import IU1772UniformDecode
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


def append (F i l x y : ZFSet.{u}) := insert (pair i (ins l x y)) F
theorem included : F ⊆ append F i l x y := fun _ k => mem_insert_of_mem _ k
theorem added : pair i (ins l x y) ∈ append F i l x y := mem_insert _ _

theorem append_prefix (p : Prefix O i F) (s : Step i j)
    (lo : l ∈ O) (xo : x ∈ O) (yo : y ∈ O) (ok : Good i l x y) :
    Prefix O j (append F i l x y) := by
  have old (k) (h : k ∈ i) {z} (e : pair k z ∈ append F i l x y) : pair k z ∈ F := by
    rcases mem_insert_iff.mp e with a|a
    · have eq := (pair_inj.mp a).1
      subst k
      exact (mem_asymm h h).elim
    exact a
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a e
    rcases mem_insert_iff.mp e with rfl|k
    · exact pair_mem_prod.mpr ⟨s.1,pair_mem_prod.mpr ⟨lo,pair_mem_prod.mpr ⟨xo,yo⟩⟩⟩
    obtain ⟨k,h,z,m,rfl⟩ := mem_prod.mp (p.1.1 k)
    exact pair_mem_prod.mpr ⟨s.2.1 _ h,m⟩
  · intro k h
    rcases s.2.2 _ h with ki|rfl
    · obtain ⟨v,r,b⟩ := p.1.2 _ ki
      exact ⟨v,included r,fun _ e => b _ (old k ki e)⟩
    refine ⟨_,added,?_⟩
    intro y e
    rcases mem_insert_iff.mp e with a|a
    · exact (pair_inj.mp a).2
    have b := (pair_mem_prod.mp (p.1.1 a)).1
    exact (mem_asymm b b).elim
  intro k h
  rcases s.2.2 _ h with ki|rfl
  · obtain ⟨a,b,x,r,w,u,q,s⟩ := p.2 _ ki
    exact ⟨a,b,x,r,w,u,included q,s⟩
  exact ⟨l,lo,x,xo,y,yo,added,ok⟩

def Compiles (N O d F : ZFSet.{u}) (φ : Sentence) :=
  ∃ i ∈ O, ∃ j ∈ O, Step i j ∧ d ⊆ i ∧
    ∃ g ∈ N, Prefix O j g ∧ F ⊆ g ∧ Parse g i φ

theorem emit (W : Space N) (om : O ∈ N) (o : Digits O) (fm : F ∈ N)
    (di : d ⊆ i) (io : i ∈ O) (p : Prefix O i F) (lo : l ∈ O) (xo : x ∈ O) (yo : y ∈ O)
    (ok : Good i l x y) {h : ZFSet.{u}} (sub : h ⊆ F)
    {φ : Sentence} (k : Parse (append F i l x y) i φ) :
    Compiles N O d h φ := by
  obtain ⟨b,rfl⟩ := (o.2 _).mp io
  have s := num_step.{u} b
  have a := fun {z} (u : z ∈ O) => W.down om u
  have m := insert_mem W (W.pairing (a io) (W.pairing (a lo) (W.pairing (a xo) (a yo)))) fm
  exact ⟨_,io,_,o.mem (b+1),s,di,_,m,append_prefix p s lo xo yo ok,fun _ e => included (sub e),k⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
