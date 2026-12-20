// SPDX-License-Identifier: Apache-2.0
#![no_std]

#[link(wasm_import_module = "input")]
unsafe extern "C" {
    fn read(offset: u32) -> u32;
}

#[link(wasm_import_module = "output")]
unsafe extern "C" {
    fn write(byte: u32);
}

#[unsafe(no_mangle)]
pub extern "C" fn uppercase(len: u32) {
    for offset in 0..len {
        // The host checks every offset and returns a byte or traps.
        let byte = unsafe { read(offset) } as u8;
        unsafe { write(byte.to_ascii_uppercase() as u32) };
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}
