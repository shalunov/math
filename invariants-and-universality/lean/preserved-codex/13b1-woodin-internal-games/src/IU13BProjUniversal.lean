import IU13BProjIndex

/-! Uniform openness includes the code as an extra Cantor coordinate.
The shared neighborhood length covers the parameter bit read by the packet. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}

variable {T U : M.obj}

theorem joint_hit (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega)
    (hr : real M r) (h : Hit M M.omega d r x y a b) :
    ∃ k, M.mem k M.omega ∧ ∀ r' x' y' a' b', M.Map a' M.omega M.omega →
      M.Map b' M.omega M.omega → same M k r r' → same M k x x' → same M k y y' →
      extendsAt M k a a' → extendsAt M k b b' → Hit M M.omega d r' x' y' a' b' := by
  obtain ⟨n,s,t,p,q,z,j,u,h',k,l⟩ := h
  have mj := (M.laws.power_spec _ _).mp hr _ l
  obtain ⟨i,hi,e,f⟩ := two_lengths u.1 (M.laws.infinity.1.2 _ mj)
  have ji := f _ ((M.mem_succ _ _).mpr (.inr rfl))
  refine ⟨i,hi,?_⟩
  intro r' x' y' a' b' ma' mb' sr sx sy ea eb
  have c : Query M M.omega d x y a b n j := ⟨s,t,p,q,z,u,h',k⟩
  obtain ⟨s',t',p',q',z',u',h'',k'⟩ := query_local ma mb ma' mb' (sx.restrict e) (sy.restrict e)
    (fun _ n' => ea _ (e _ n')) (fun _ n' => eb _ (e _ n')) c
  exact ⟨_,_,_,_,_,_,_,u',h'',k',(sr _ ji).mp l⟩

theorem universal_matrix (hp : M.Product (M.power M.omega) (M.power M.omega) P)
    (hY : Baire M Y) (hq : M.Product Y Y Q) (ht : M.Product P Q T) :
    ∃ d U, Numbering M d ∧ M.Map U (M.power M.omega) (M.power T) ∧
      (∀ R, M.sub R T ∧ OpenMatrix M R ↔ ∃ r, real M r ∧ M.app U r = R) ∧
      (∀ x y a b, real M x → real M y → M.Map a M.omega M.omega → M.Map b M.omega M.omega →
        ∃ G, M.Map G M.omega M.omega ∧
          (∀ n, M.mem n M.omega → Query M M.omega d x y a b n (M.app G n)) ∧
          ∀ r, real M r → (matrix M (M.app U r) x y a b ↔
            ∃ n, M.mem n M.omega ∧ M.mem (M.app G n) r)) ∧
      ∀ r x y a b, real M r → real M x → real M y → M.Map a M.omega M.omega →
        M.Map b M.omega M.omega → matrix M (M.app U r) x y a b →
          ∃ n, M.mem n M.omega ∧ ∀ r' x' y' a' b', real M r' → real M x' → real M y' →
            M.Map a' M.omega M.omega → M.Map b' M.omega M.omega →
            same M n r r' → same M n x x' → same M n y y' →
            extendsAt M n a a' → extendsAt M n b b' → matrix M (M.app U r') x' y' a' b' := by
  obtain ⟨d,m⟩ := numbering M
  obtain ⟨U,u,h,k⟩ := simultaneous_open m hp hY hq ht
  refine ⟨d,U,m,u,k,?_,?_⟩
  · intro x y a b hx hy ma mb
    obtain ⟨G,w,q',e⟩ := query_sequence m x y ma mb
    exact ⟨G,w,q',fun r hr => (h r hr _ _ _ _ hx hy ma mb).trans (e r)⟩
  intro r x y a b hr hx hy ma mb v
  obtain ⟨n,hn,g⟩ := joint_hit ma mb hr ((h r hr _ _ _ _ hx hy ma mb).mp v)
  refine ⟨n,hn,?_⟩
  intro r' x' y' a' b' hr' hx' hy' ma' mb' sr sx sy ea eb
  exact (h r' hr' _ _ _ _ hx' hy' ma' mb').mpr (g _ _ _ _ _ ma' mb' sr sx sy ea eb)

end IU13B.ModelBT.Wadge.Projective
