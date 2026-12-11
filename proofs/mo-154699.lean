import OMAStatements.S_mo_154699
open OMA.S_mo_154699
theorem OMA.solution : type_of% @OMA.S_mo_154699.main := fun {X Y} f =>
  ⟨fun F G => ⟨⟨⟨fun g x z => g (f x) ⟨⟨x, rfl⟩, z⟩, fun h y ⟨⟨x, hx⟩, z⟩ => hx ▸ h x z, fun g => funext fun y => funext fun ⟨⟨x, hx⟩, a⟩ => by subst hx; rfl, fun _ => rfl⟩⟩,
    ⟨⟨fun h y g ⟨x, hx⟩ => h x (hx.symm ▸ g), fun h x g => h (f x) g ⟨x, rfl⟩, fun _ => rfl, fun h => funext fun y => funext fun g => funext fun ⟨x, hx⟩ => by subst hx; rfl⟩⟩⟩,
   fun F => ⟨Set.ext fun y => ⟨fun ⟨⟨⟨x, hx⟩, z⟩⟩ => ⟨x, ⟨z⟩, hx⟩, fun ⟨x, ⟨z⟩, hx⟩ => ⟨⟨⟨x, hx⟩, z⟩⟩⟩, Set.ext fun y => ⟨fun ⟨g⟩ x hx => ⟨g ⟨x, hx⟩⟩, fun h => ⟨fun x => (h x.1 x.2).some⟩⟩⟩,
   fun _ U V => ⟨⟨fun h => interior_maximal (fun y hy x hx => h (show f x ∈ (V : Set Y) from hx ▸ hy)) V.isOpen, fun h x hx => interior_subset (h hx) x rfl⟩, fun hf => ⟨hf _ U.isOpen, Set.image_subset_iff⟩⟩⟩
