import QODomains
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

open IU823FO IU622F
variable {B : Model.{u}} {mode : IU622.Mode} {L : IU622.Data (native B) mode}
  {P T V W d p : B.obj}

namespace Conj
variable (c : Conj L)

theorem inverse_image (h : IU621.ZF (native B)) (sub : (native B).sub T L.C) :
    (native B).sub ((native B).app c.w.g T) (Cantor (native B)) ∧
    c.e.Image ((native B).app c.w.g T) T := by
  have a := (h.power _ _).mpr sub
  have b := (h.power _ _).mp (c.w.back.2 _ a).1
  have eq := c.image _ b
  rw [c.w.right _ a] at eq
  exact ⟨b,eq⟩

/-- The same image set, tested at every length in the model's omega. -/
theorem perfect_iff (h : IU621.ZF (native B))
    (sub : (native B).sub P (Cantor (native B))) (v : c.e.Image P T) :
    IU621.Perfect (native B) P ↔ IU622F.Perfect B L.C T := by
  have pref {x y n} (hx : B.mem x (Cantor (native B))) (hy : B.mem y (Cantor (native B)))
      (hn : B.mem n B.omega) :=
    Recipient.supportAgree (B := B) h ((L.cantor _).mp (c.e.map.2 _ hx).1)
      ((L.cantor _).mp (c.e.map.2 _ hy).1) (c.support _ hx) (c.support _ hy) hn
  constructor
  · rintro ⟨_,⟨x,hx⟩,cl,sp⟩
    refine ⟨c.e.image_sub v sub,⟨_,(v _).mpr ⟨x,hx,rfl⟩⟩,?_,?_⟩
    · intro y hy loc
      obtain ⟨a,ha,rfl⟩ := c.e.onto _ hy
      apply (c.e.image_mem v sub ha).mpr
      apply cl _ ha
      intro n hn
      obtain ⟨z,hz,ag⟩ := loc ⟨n,hn⟩
      obtain ⟨b,hb,rfl⟩ := (v _).mp hz
      exact ⟨b,hb,(pref ha (sub _ hb) hn).mp ag⟩
    · intro y hy n
      obtain ⟨a,ha,rfl⟩ := (v _).mp hy
      obtain ⟨b,hb,ag,ne⟩ := sp _ ha n.v n.ok
      exact ⟨_,(v _).mpr ⟨b,hb,rfl⟩,
        fun k => ne (c.e.inj _ _ (sub _ ha) (sub _ hb) k.symm),
        (pref (sub _ ha) (sub _ hb) n.ok).mpr ag⟩
  · rintro ⟨_,⟨x,hx⟩,cl,sp⟩
    obtain ⟨a,ha,_⟩ := (v _).mp hx
    refine ⟨sub,⟨a,ha⟩,?_,?_⟩
    · intro y hy loc
      apply (c.e.image_mem v sub hy).mp
      apply cl _ (c.e.map.2 _ hy).1
      intro n
      obtain ⟨b,hb,ag⟩ := loc n.v n.ok
      exact ⟨_,(v _).mpr ⟨b,hb,rfl⟩,(pref hy (sub _ hb) n.ok).mpr ag⟩
    · intro y hy n hn
      obtain ⟨z,hz,ne,ag⟩ := sp _ ((v _).mpr ⟨y,hy,rfl⟩) ⟨n,hn⟩
      obtain ⟨b,hb,rfl⟩ := (v _).mp hz
      exact ⟨b,hb,(pref (sub _ hy) (sub _ hb) hn).mp ag,
        fun k => ne (congrArg ((native B).app c.e.f) k.symm)⟩

end Conj
end IU622Bind
