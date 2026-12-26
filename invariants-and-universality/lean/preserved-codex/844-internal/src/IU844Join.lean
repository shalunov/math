import IU844Wages
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem Paid.join {f h J₀ J₁ : M}
    (p₀ : Paid A.w r.val D.val R p J₀ U f) (p₁ : Paid A.w r.val D.val R p J₁ V h)
    (d : Disj U V) (un : Union U V T) (dj : Disj J₀ J₁) (uj : Union J₀ J₁ J)
    (mg : Graph g T) (mf : Graph f U) (mh : Graph h V) (ug : Union f h g) :
    Paid A.w r.val D.val R p J T g := by
  intro a ar
  obtain ⟨X₀,Z₀,x₀,z₀,c₀⟩ := p₀ a ar
  obtain ⟨X₁,Z₁,x₁,z₁,c₁⟩ := p₁ a ar
  obtain ⟨X,ux⟩ := A.zf.union₂ X₀ X₁
  obtain ⟨Z,uz⟩ := A.zf.union₂ Z₀ Z₁
  have dx : Disj X₀ X₁ := fun x h k => dj x (x₀.sub x h) (x₁.sub x k)
  obtain ⟨dz,lz⟩ := z₀.join z₁ d un (fun x y f => (ug.app x y).2 (.inl f))
    (fun x y h => (ug.app x y).2 (.inr h)) mg mf mh uz
  refine ⟨X,Z,?_,lz,(share_iff r D X Z).2 ?_⟩
  · intro x
    rw [ux x,x₀ x,x₁ x,uj x,or_and_right]
  · obtain ⟨u,v,su,sv,le⟩ := (share_iff r D X₀ Z₀).1 c₀
    obtain ⟨i,j,si,sj,le'⟩ := (share_iff r D X₁ Z₁).1 c₁
    refine ⟨u+i,v+j,su.union si dx ux,sv.union sj dz uz,?_⟩
    rw [mul_add,mul_add]
    exact add_le_add le le'

def Coherent (μ l g : M) : Prop :=
  ∀ n i s u y x, n ∈ᵐ l → App μ n i → App g s y → App g u x → PrefixEq s u i →
    ∀ v, App y n v ↔ App x n v

theorem FO.coherent (μ l : M) : Internal₁ (Coherent μ l) := by
  intro α g hg
  have hg₆ := FO.lift (FO.lift₅ hg)
  unfold Coherent
  repeat' first | apply FO.pref | in_step

def Matching (p n s J : M) : Prop :=
  ∀ i y, i ∈ᵐ J → App p i y → PrefixEq s y n

theorem FO.matching (p : M) : Internal₃ (Matching p) := by
  intro α n s j hn hs hj
  unfold Matching
  repeat' first | apply FO.pref | in_step

def Output (w r D R p μ l Y n s J T : M) : Prop :=
  ∃ g, Maps g T Y ∧ (∀ x y, App g x y → PrefixEq s y n) ∧
    Coherent μ l g ∧ Paid w r D R p J T g

theorem FO.output (w r D R p μ l Y : M) : Internal₄ (Output w r D R p μ l Y) := by
  intro α n s j t hn hs hj ht
  unfold Output
  repeat' first | apply FO.maps | apply FO.pref | apply FO.coherent | apply FO.paid | in_step

end IU844
