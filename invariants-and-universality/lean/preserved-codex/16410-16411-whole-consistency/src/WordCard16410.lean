import SignedAmalgam16410

/-! Same-model bounds for arbitrary internally finite signed words.
The proof does not assume closure of k under countable powers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k A B C n : M.obj}

theorem omega_sub (hk : M.InfiniteCard k) : M.sub M.omega k :=
  hk.2.elim (fun e => e.symm ▸ (show M.sub M.omega M.omega from fun _ h => h)) (hk.1.1.1 _)

theorem prod_small (hk : M.InfiniteCard k) (P : M.Product A B C)
    (a : M.AtMost A k) (b : M.AtMost B k) : M.AtMost C k := by
  obtain ⟨_,q⟩ := M.cartesian k k
  exact ZFCModel.trans (product_bound P q a b) (square hk q)

theorem finite_functions_small (hk : M.InfiniteCard k) (a : M.AtMost A k) :
    ∀ n, M.mem n M.omega → ∀ F, (∀ f, M.mem f F → M.Map f n A) → M.AtMost F k := by
  refine M.induct (push A (M.env k))
    (fun s => ∀ F, (∀ f, M.mem f F → M.Map f (s 0) (s 1)) → M.AtMost F (s 2))
    (by repeat first | apply D.atMost | apply D.graph | apply D.imp | apply D.every | apply D.atom)
    ?_ ?_
  · change ∀ F, (∀ f, M.mem f F → M.Map f M.empty A) → M.AtMost F k
    intro F p
    apply sub_bound
    intro f hf
    have e := M.map_ext (p f hf) (empty_map A) (fun i hi => (M.laws.empty_spec i hi).elim)
    exact e.symm ▸ omega_sub hk _ M.laws.infinity.1.1
  intro n _ ih
  change ∀ F, (∀ f, M.mem f F → M.Map f n A) → M.AtMost F k at ih
  change ∀ F, (∀ f, M.mem f F → M.Map f (M.succ n) A) → M.AtMost F k
  intro F H
  obtain ⟨G,r⟩ := M.map_space n A
  obtain ⟨P,p⟩ := M.cartesian G A
  obtain ⟨R,J⟩ := M.relate F P (M.env n)
    (fun s => ∃ g x, s 1 = M.ordered g x ∧ M.atPair (s 0) (s 2) x ∧ Prefix M g (s 0))
    (by unfold Prefix; sets16410)
  change M.Rel F P R (fun f t => ∃ g x, t = M.ordered g x ∧ M.atPair f n x ∧ Prefix M g f) at J
  refine ZFCModel.trans (disjoint_codes J ?_ ?_) (prod_small hk p (ih _ (fun g => (r g).mp)) a)
  · intro f hf
    obtain ⟨g,hg,pre⟩ := restrict_prefix (H f hf) (show M.sub n (M.succ n) from
      fun _ u => (M.mem_succ _ _).mpr (.inl u))
    have x := (H _ hf).2 _ ((M.mem_succ _ _).mpr (.inr rfl))
    exact ⟨_,(p _).mpr ⟨_,_,(r _).mpr hg,x.1,rfl⟩,_,_,rfl,x.2,pre⟩
  rintro f h _ hf hh hp ⟨g,x,rfl,fx,gf⟩ ⟨w,y,eq,hy,wh⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  obtain ⟨_,_,a,_,b⟩ := (p _).mp hp
  obtain ⟨rfl,rfl⟩ := ordered_inj b
  apply M.map_ext (H _ hf) (H _ hh)
  intro i hi
  rcases (M.mem_succ _ _).mp hi with lt|rfl
  · have k := ((r _).mp a).2 _ lt
    exact (map_at (H _ hf) (gf _ _ k.2)).trans (map_at (H _ hh) (wh _ _ k.2)).symm
  exact (map_at (H _ hf) fx).trans (map_at (H _ hh) hy).symm

theorem signed_size (T : SignedGroupChart M A) (hk : M.InfiniteCard k) (a : M.AtMost A k) :
    M.AtMost T.group.carrier k := by
  have ωk := omega_sub hk
  have two : M.sub M.two M.omega :=
    M.omega_ord.1 _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))
  have letters := prod_small hk T.signed.letters a (sub_bound (fun i hi => ωk _ (two i hi)))
  obtain ⟨R,r⟩ := M.relate M.omega T.group.carrier (M.env k)
    (fun s => ∃ f, s 1 = M.ordered (s 0) f) (by sets16410)
  change M.Rel M.omega T.group.carrier R (fun i w => ∃ f, w = M.ordered i f) at r
  refine cover_bound (r := R) hk (sub_bound ωk) ?_ ?_
  · intro w hw
    obtain ⟨i,f,eq,iw,_⟩ := (T.word_iff w).mp hw
    exact ⟨i,iw,(r.2 _ _ iw hw).mpr ⟨f,eq⟩⟩
  intro i iw X u
  obtain ⟨F,v⟩ := M.map_space i T.letters
  obtain ⟨J,j⟩ := M.relate X F (M.env i)
    (fun s => s 0 = M.ordered (s 2) (s 1)) (by sets16410)
  change M.Rel X F J (fun w f => w = M.ordered i f) at j
  refine ZFCModel.trans (disjoint_codes j ?_ (fun _ _ _ _ _ _ e h => e.trans h.symm))
    (finite_functions_small hk letters _ iw _ (fun f => (v f).mp))
  intro w hw
  obtain ⟨a,b⟩ := (u _).mp hw
  obtain ⟨f,rfl⟩ := (r.2 _ _ iw a).mp b
  exact ⟨f,(v _).mpr (code_read.mp ((T.word_iff _).mp a)).2.1,rfl⟩
end IU16410.DouchaMixed
